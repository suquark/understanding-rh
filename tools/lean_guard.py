"""Concurrent, measured local Lean runs on macOS. Independent of the proof.
Keep the system reserve proportional on machines with less than 96 GiB.
This guard samples resource use; it is not a kernel memory limit.
"""
import ctypes as C
import datetime as dt
import fcntl
import json
import os
from pathlib import Path
from contextlib import contextmanager
import re
import signal
import subprocess as sp
import sys
import time

GiB = 1 << 30
ROOT = Path(os.environ.get('RH_GUARD_DIR', Path(__file__).resolve().parents[1] / '.build' / 'guard'))
LIMITS = dict(footprint=5*GiB, rss=10*GiB, swap=128<<20,slots=8,
              pool_footprint=14*GiB,pool_rss=24*GiB)
RAM = os.sysconf('SC_PHYS_PAGES') * os.sysconf('SC_PAGE_SIZE')
if RAM <= 0:
    raise RuntimeError('Could not determine physical memory for the Lean guard')
LIMITS['slots'] = min(LIMITS['slots'], max(1, RAM // (12*GiB)))
POLL = .2
TRACE = Path(os.environ.get('STAGE', str(Path.cwd()/'.build/main/lib')).split(os.pathsep)[0]).resolve().parent/'lean-events.jsonl'
TOKEN = str(TRACE)

def snapshot():
    vm = sp.check_output(['/usr/bin/vm_stat'], text=True, timeout=4)
    page = int(re.search(r'page size of (\d+)', vm)[1])
    def pages(label):
        return int(re.search('^'+label+r':\s+(\d+)',vm,re.M)[1]) * page
    pressure = sp.check_output(['/usr/bin/memory_pressure','-Q'], text=True, timeout=4)
    pct = int(re.search(r'free percentage:\s*(\d+)',pressure)[1])
    return dict(free=pages('Pages free'),inactive=pages('Pages inactive'),
                swapouts=pages('Swapouts'),pct=pct)

def event(root,**data):
    row=dict(time=dt.datetime.now().astimezone().isoformat(),wall_ns=time.time_ns(),**data)
    if 'module' not in row:
        row['module']=next((x for x in reversed(sys.argv) if x.endswith('.lean')),row['name'])
    payload=(json.dumps(row)+'\n').encode()
    for path in [root/'events.jsonl',TRACE]:
        path.parent.mkdir(parents=True,exist_ok=True)
        with path.open('ab',buffering=0) as log:
            log.write(payload)

def safe(h, start, lim):
    if h['free']+h['inactive'] < min(24*GiB, RAM//4) or h['pct'] < 50:
        raise RuntimeError('system memory reserve is low')
    if h['swapouts'] - start['swapouts'] >= lim['swap']:
        raise RuntimeError('swap activity increased during this check')

def usage(pid):
    # macOS SDK sys/resource.h, rusage_info_v0. Only our own immediate child.
    proc = C.CDLL('/usr/lib/libproc.dylib',use_errno=True)
    v = (C.c_uint64*12)()
    if proc.proc_pid_rusage(pid,0,C.byref(v)):
        raise OSError(C.get_errno(),'proc_pid_rusage')
    return dict(rss=int(v[8]),footprint=int(v[9]))

@contextmanager
def registry(root):
    # Only the short accounting step is locked. The Lean processes run together.
    fd=root/'registry.lock'
    data=root/'running.json'
    with fd.open('a+') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        jobs=json.loads(data.read_text()) if data.exists() else {}
        for key in list(jobs):
            with (root/('slot-'+key)).open('a+') as slot:
                try:fcntl.flock(slot,fcntl.LOCK_EX|fcntl.LOCK_NB)
                except BlockingIOError:continue
                del jobs[key]
        yield jobs
        tmp=root/'running.tmp'
        tmp.write_text(json.dumps(jobs))
        tmp.replace(data)

def totals(jobs):
    return {k:sum(rec[k] for rec in jobs.values()) for k in ('rss','footprint')}

def reserve(root,lim,name):
    until=time.monotonic()+90
    while time.monotonic()<until:
        stop=root/'halted'
        if stop.exists():raise RuntimeError('already on hold: '+stop.read_text().strip()[:160])
        h=snapshot()
        with registry(root) as jobs:
            total=totals(jobs)
            # Some jobs map up to 3.5 GiB within four seconds. Their first
            # sample can still be zero. Reserve that headroom on admission.
            now=time.time()
            pending_rss = sum(max(r["rss"], 7*GiB//2 if now-r.get("started",now)<3.6
                                  else 2*GiB) for r in jobs.values())
            if (pending_rss+7*GiB//2 <= lim['pool_rss']*.94 and h['free']+h['inactive']>=min(32*GiB, RAM//3) and h['pct']>=60
                    and len(jobs)<lim['slots'] and total['footprint']<lim['pool_footprint']*.7
                    and total['rss']<lim['pool_rss']*.7 and
                    all(time.time()-j['time']<3 for j in jobs.values())):
                # A departing job may have cleared its registry entry just
                # before releasing the slot lock. Keep all resource checks
                # above and try the other slots before the next sample.
                for i in range(lim['slots']):
                    key=str(i)
                    if key in jobs:
                        continue
                    slot=(root/('slot-'+key)).open('a+')
                    try:
                        fcntl.flock(slot,fcntl.LOCK_EX|fcntl.LOCK_NB)
                    except BlockingIOError:
                        slot.close()
                        continue
                    jobs[key]=dict(name=name,trace=TOKEN,rss=0,footprint=0,started=now,time=now)
                    return key,slot,h
        time.sleep(.3)
    raise RuntimeError('no safe slot for 90 seconds')

def sample(root,key,lim,obs):
    with registry(root) as jobs:
        jobs[key].update(obs,time=time.time())
        total=totals(jobs)
        for k,v in total.items():
            if v>=lim['pool_'+k]:
                largest=max(jobs,key=lambda i:jobs[i][k])
                if key==largest:raise RuntimeError('aggregate '+k+' threshold reached')
        ours={i:r for i,r in jobs.items() if r.get('trace')==TOKEN}
        return total,totals(ours)

def monitor(cmd, root=ROOT, lim=LIMITS, *, name='test'):
    root.mkdir(parents=True,exist_ok=True)
    stop=root/'halted'
    try:key,slot,start=reserve(root,lim,name)
    except Exception as e:
        print('Lean launch withheld:',str(e),file=sys.stderr)
        return 75
    with slot:
        p=None
        peak=dict(rss=0,footprint=0)
        combined=dict(peak)
        this_build=dict(peak)
        start_time=time.monotonic()
        try:
            env=dict(os.environ,LEAN_NUM_THREADS='1')
            h=start
            next_check=start_time+.4
            # A surviving child retains its slot even if the supervisor exits.
            p=sp.Popen(cmd,env=env,pass_fds=(slot.fileno(),))
            event(root,kind='start',name=name,pid=p.pid,slot=key,system=h)
            while p.poll() is None:
                try:
                    obs=usage(p.pid)
                except OSError:
                    if p.poll() is not None:break
                    raise
                for k,v in obs.items():
                    peak[k]=max(v,peak[k])
                    if v>=lim[k]:raise RuntimeError(k+' threshold reached')
                total,part=sample(root,key,lim,obs)
                for k,v in part.items():this_build[k]=max(this_build[k],v)
                for k,v in total.items():combined[k]=max(combined[k],v)
                if time.monotonic()>=next_check:
                    h=snapshot()
                    safe(h,start,lim)
                    next_check=time.monotonic()+.4
                try:p.wait(timeout=POLL)
                except sp.TimeoutExpired:pass
            if p.returncode < 0:raise RuntimeError('child stopped by signal '+str(-p.returncode))
            event(root,kind='end',name=name,pid=p.pid,code=p.returncode,
                  seconds=round(time.monotonic()-start_time,2),peak=peak,pool=combined,build_pool=this_build,system=h)
            return p.returncode
        except BaseException as e:
            if p is not None and p.poll() is None:
                p.terminate()
                try:p.wait(timeout=1)
                except sp.TimeoutExpired:
                    p.kill()
                    p.wait()
            msg=f'{name}: {e!r}'
            stop.write_text(msg+'\n')
            event(root,kind='hold',name=name,reason=msg,peak=peak,pool=combined,build_pool=this_build)
            print('Local Lean checks on hold:',msg,file=sys.stderr)
            return 75
        finally:
            with registry(root) as jobs:jobs.pop(key,None)

def main():
    if sys.platform!='darwin':
        raise SystemExit('Only macOS has this local memory guard.')
    signal.signal(signal.SIGTERM,lambda *_:sys.exit(143))
    args=sys.argv[1:]
    if any(x.startswith(('-j','-M','--threads','--memory')) for x in args):
        raise SystemExit('Thread count and Lean memory are set by the local guard.')
    lean=Path(os.environ['LEAN_SYSROOT'])/'bin/lean'
    name=next((Path(x).name for x in reversed(args) if x.endswith('.lean')),'version')
    return monitor([str(lean),'-j1','--memory=8192','-DautoImplicit=false']+args,name=name)

if __name__=='__main__':
    sys.exit(main())
