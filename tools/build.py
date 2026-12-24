"""Build a self-contained Lean import graph with memory monitoring and per-module receipts."""
from __future__ import annotations
from pathlib import Path
import argparse, concurrent.futures as pool, hashlib, json, os, re, subprocess, time
from collections import defaultdict, deque
repo=Path(__file__).resolve().parents[1]
os.chdir(repo)
ALLOWED=set(words_file for words_file in Path('inventory/imports.txt').read_text().splitlines())
lib=Path(os.environ.get("RH_MATHLIB",repo/'.lake/packages/mathlib')).resolve()
PATTERN=re.compile("^\\s*(?:(?:public|meta)\\s+)*import\\s+(?:all\\s+)?([\\w.']+)\\s*(?:--[^\\n]*)?$",re.M)
EXTERNAL={'Init','Lean','Std','Mathlib','Batteries','Aesop','Qq'}
PARTS=('.olean','.olean.private','.olean.server','.ir','.ir.sig')
def sha(b):return hashlib.sha256(b).hexdigest()
def filehash(p):return sha(p.read_bytes())
def check(b,s):
    if not b:raise ValueError(s)
def source(n):return Path(*n.split('.')).with_suffix('.lean')
def name(p):return '.'.join(p.with_suffix('').parts)
def words(x):return x.read_text().splitlines()
def graph(roots,root=repo):
    g={};external={};digests={};counts={};heights={};stack=set()
    def walk(n):
        if n in digests:return digests[n]
        check(n not in stack, 'import cycle through '+n)
        stack.add(n)
        p=source(n)
        check(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(root),str(p))
        raw=p.read_bytes();s=raw.decode('utf-8')
        counts[n]=len(s.splitlines())
        deps=list(dict.fromkeys(PATTERN.findall(s)))
        ds=[d for d in deps if d.split('.')[0] not in EXTERNAL]
        external[n]=[d for d in deps if d not in ds]
        for d in external[n]:check(not source(d).exists(),'external module is shadowed by '+d)
        for d in ds:check(d in ALLOWED,'foreign project import '+d+' in '+n)
        tokens=[n,filehash(p),*(walk(d) for d in ds)]
        heights[n]=max((heights[d] for d in ds),default=-1)+1
        g[n]=ds;digests[n]=sha('\0'.join(tokens).encode())
        stack.remove(n)
        return digests[n]
    for n in roots:walk(n)
    return g,external,digests,counts,heights
def run():
    cli=argparse.ArgumentParser()
    cli.add_argument('roots',nargs='*',default=Path('inventory/roots.txt').read_text().splitlines())
    cli.add_argument('--jobs',type=int,default=3)
    cli.add_argument('--out',default='.build/main')
    cli.add_argument('--graph',action='store_true')
    cli.add_argument('--only',nargs='*',help='compile only these modules and their dependencies')
    args=cli.parse_args()
    home=Path(args.out).resolve()
    check(home.is_relative_to(repo/'.build'),'choose a private directory under .build')
    home.mkdir(parents=True,exist_ok=True)
    stage=home/'lib';logs=home/'logs';receipts=home/'receipts'
    for d in [logs,stage,receipts]:d.mkdir(exist_ok=True)
    env={**os.environ,'STAGE':str(stage),'RH_MATHLIB':str(lib)}
    lean=['sh','tools/lean.sh']
    version=subprocess.check_output(lean+['--version'],env=env,text=True).strip()
    check('version 4.34.1,' in version,version)
    pins=json.loads(Path('tools/library.json').read_text())
    for item,h in pins['files'].items():check(filehash(lib/item)==h,'library '+item)
    fmt=sha((version+filehash(Path('tools/library.json'))+'-DautoImplicit=false').encode())
    g,ext,digests,counts,heights=graph(args.roots)
    obj=dict(roots=args.roots,version=version,config=fmt,imports=g,external=ext,hashes=digests,lines=counts)
    spec=home/'manifest.json'
    spec.write_text(json.dumps(obj,indent=1,sort_keys=True)+'\n')
    (home/'modules.txt').write_text('\n'.join(g)+'\n')
    print('project modules',len(g),'physical lines',sum(counts.values()),'height',max(heights.values()),flush=True)
    if args.graph:return
    work=set(g)
    if args.only:
        work=set(graph(args.only)[0])
        check(work<=g.keys(),'not in selected roots')
    depth={};dependents=defaultdict(set)
    for n in reversed(g):
        depth[n]=max((depth[j] for j in dependents[n]),default=-1)+1
        for d in g[n]:dependents[d].add(n)
    def path(n):return stage/source(n)
    def record(n):return receipts/(n+'.json')
    def outputs(n):
        return {a:filehash(path(n).with_suffix(a)) for a in PARTS if path(n).with_suffix(a).is_file()}
    done=set()
    for n,ds in g.items():
        if n not in work or not set(ds)<=done:continue
        r=record(n)
        if r.exists():
            t=json.loads(r.read_text())
            if t['config']==fmt and t['hash']==digests[n] and '.olean' in t['outputs'] and t['outputs']==outputs(n):
                done.add(n)
    cached=len(done)
    print('verified previous receipts',len(done),'to compile',len(work-done),'workers',args.jobs,flush=True)
    def build(n):
        p=path(n);p.parent.mkdir(exist_ok=True,parents=True)
        dest=p.with_suffix('.olean'); log=logs/(n+'.log')
        # A source can switch between module and legacy import syntax.
        # Lean's legacy writer does not overwrite old split olean files.
        # Keep the last set outside LEAN_PATH until the replacement is built.
        for suffix in PARTS:
            old=p.with_suffix(suffix)
            if old.is_file():
                saved=home/'previous'/source(n).with_suffix(suffix)
                saved.parent.mkdir(exist_ok=True,parents=True)
                old.replace(saved)
        t=time.monotonic()
        with log.open('wb') as out:
            rc=subprocess.run(lean+['-R',str(repo),'-o',str(dest),str(source(n))],
                stdout=out,stderr=subprocess.STDOUT,env=env).returncode
        duration=round(time.monotonic()-t,3)
        if rc: return rc,duration
        r=record(n);data=outputs(n)
        check('.olean' in data,'missing output for '+n)
        recordData={'module':n,'seconds':duration,'config':fmt,'hash':digests[n],
                    'outputs':data,'log':filehash(log),'source':filehash(source(n))}
        r.with_suffix('.pending').write_text(json.dumps(recordData,sort_keys=True)+'\n')
        r.with_suffix('.pending').replace(r)
        return 0,duration
    queue=work-done; active={}; failed=[]; halt=home/'stop'
    def status():
        snap=dict(goal=len(work),done=len(done),cached=cached,failed=failed,active=list(active.values()),waiting=len(queue))
        (home/'partial.json').write_text(json.dumps(snap,indent=1)+'\n')
        (home/'partial.json').replace(home/'status.json')
    status()
    with pool.ThreadPoolExecutor(max_workers=max(1,min(8,args.jobs))) as threads:
        while queue or active:
            ready=sorted((n for n in queue if set(g[n])<=done),key=lambda n:(-depth[n],-len(dependents[n]),n))
            if not halt.is_file():
                for n in ready[:max(0,min(8,args.jobs)-len(active))]:
                    queue.remove(n);active[threads.submit(build,n)]=n
            status()
            if not active:break
            for future in pool.wait(active,return_when=pool.FIRST_COMPLETED).done:
                n=active.pop(future)
                rc,dt=future.result()
                if rc:
                    failed.append(n)
                    print('FAILED',n,'code',rc,'seconds',dt,flush=True)
                    if rc==75:halt.write_text('Memory guard stopped this run.\n')
                else:
                    done.add(n);print('checked',len(done),n,dt,flush=True)
    status()
    print('verified',len(done),'failed',len(failed),'blocked',len(queue),flush=True)
    if failed or queue or done!=work:raise SystemExit(1)
    # Re-read the tree. Reject a mixed build even if sources changed while Lean was running.
    current=graph(args.roots)
    check(current[2]==digests,'Sources changed while the build ran. Run again.')
    print('EXIT 0')
if __name__=='__main__':run()
