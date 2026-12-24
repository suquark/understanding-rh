"""Check the interval arithmetic independently or validate five runtime logs."""
import argparse
import math
from pathlib import Path
import re
import subprocess
import sys

project=Path(__file__).resolve().parents[1]
here=project/'Tests'
report='Checked 1080 cells and 288 meshes against independent interval products.'
table='Independent tent tables. 6 roots reach 55 IR declarations including 21 listed externals.'
# Test also reaches two integer-sum specializations and two closed constants
# through SignalCheck.column. No change to the external whitelist.
entries={'Test':(134,1346,37),'WindowIR':(51,347,30)}
coverage=[(12,220),(1,81),(1,92),(1,99),(13,101),(1,208),(1,248),(1,249)]
checks=('CertificateRuntime','GapRuntime','GapCenters','WindowIR','Test')
def require(condition,why):
    if not condition:raise SystemExit('FAIL: '+why)

def independent():
    # Compute products by differences of the cumulative prime product.
    # This path does not use the Lean iterator over half-open intervals.
    upper=2*4*8*2**2
    flag=[False,False]+[True]*(upper-1)
    for i in range(2,math.isqrt(upper)+1):
        if flag[i]:
            for j in range(i*i,upper+1,i):flag[j]=False
    cumulative=[1]
    for p in range(1,upper+1):
        cumulative.append(cumulative[-1]*(p if flag[p] else 1))
    def passes(m,a,b):
        e=(m-1)*b
        return a**e*cumulative[b]**m >= b**e*cumulative[a]**m
    def grid(m,w,d,levels):
        for _ in range(levels):
            a=w*d
            for _ in range(w):
                if not passes(m,a,a+d):return False
                a+=d
            d*=2
        return True
    require(passes(2,1,2) and not passes(3,1,2),'right prime at equality')
    require(not passes(2,7,10),'prime at left endpoint must be excluded')
    require([grid(2,3,2**h,1) for h in range(4)]==[False,False,True,False],
            'a search must stop at 2 even though 3 fails')
    masks=[sum(1<<(a-1) for a in range(1,b+1) if passes(m,a,b))
           for b in range(2,17) for m in range(1,9)]
    meshes=[sum(1<<i for i in range(8) if grid(m,w,i+1,n))
            for n in range(1,4) for w in range(1,5) for m in range(2,5)]
    require(8*sum(range(2,17))==1080 and len(meshes)*8==288,'coverage')
    for name in ('GapRuntime','Test'):
        raw=(here/(name+'.lean')).read_text()
        for key,truth in [('actual',masks),('meshes',meshes)]:
            match=re.findall(r'#guard '+key+r' == \[([0-9,\s]+)\]',raw)
            require(len(match)==1 and list(map(int,match[0].split(',')))==truth,
                    'independent '+key+' products disagree with '+name)
    print(report)

def axioms(names):
    return ["'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]

def check_log(key,raw):
    require(not re.search(r'\berror:|\bwarning:|\bsorryAx\b',raw),'unclean log for '+key)
    lines=raw.splitlines()
    if key=='CertificateRuntime':
        require(not raw.strip(),'CertificateRuntime should be silent')
    elif key=='GapRuntime':
        names=['RampWindow.Wide.'+n for n in
               ('Runtime.spacing_iff','Runtime.half_open_block','checkCell_iff','test_iff','sound','spacing_spec')]
        require(lines==[report]+axioms(names),'GapRuntime arithmetic or axioms')
    elif key=='GapCenters':
        names=['TentTable.'+n for n in ('table_exact','number_preserved','all_pairs','print_kernel')]
        require(lines==axioms(names+['RampWindow.Wide.gap_print'])+[table],'GapCenters tables, IR or axioms')
    else:
        n,total,extern=entries[key]
        counts=coverage+([(122,1302)] if key=='Test' else [(39,302)])
        observed=[tuple(map(int,m)) for m in re.findall(r'^([0-9]+) roots reach ([0-9]+) IR declarations$',raw,re.M)]
        require(observed==counts,'isolated IR groups in '+key)
        require(lines[-1]==f'{n} roots reach {total} distinct IR declarations including {extern} listed externals',
                'IR entry, declaration or external count in '+key)
        if key=='Test':
            require(report in lines,'missing independent grid examples')
            require('OnePeriod.block reaches exactly 11 IR declarations' in lines,'length formula')
            # The two substitutions in ordered.tex use different rows.
            # At j = 2 the row is (1,4,0), so G is -S((T-3)^2).
            early = -(0 - 6*4 + 9)
            late = 40*3 - (120*9 - 160*24 + 60*45 + 6*27)
            e2, e6 = 13 - 4, 21 - 1
            z2, z6 = 4*4 - e2, 64 - 2*e6
            require(early - 4 == 13 - 2 == 4 - (-7), 'splits at j=2')
            require(late - 32 == 21 - 35 == 1 - 15, 'splits at j=6')
            for line in [f'j=2 G={early} uβ=13 uα=4 f=4 e={e2} z={z2}',
                         f'j=6 G={late} uβ=21 uα=1 f=1 e={e6} z={z6}',
                         'signed c2=2 c6=1 E2=-1 E6=-88',
                         "Z=-17 P=72 error=-89 S=1021 S'=1010 k=-129 y=5"]:
                require(line in lines, 'Expected runtime output: '+line)
    print(key+' passed.')

def main():
    args=argparse.ArgumentParser(description=__doc__)
    choice=args.add_mutually_exclusive_group()
    choice.add_argument('--logs',type=Path,help='directory containing Test.log, WindowIR.log, GapRuntime.log, GapCenters.log and CertificateRuntime.log')
    choice.add_argument('--files',nargs=5,type=Path,metavar='LOG',help='existing logs in this order: '+', '.join(checks))
    choice.add_argument('--oracle-only',action='store_true',help='verify the independent arithmetic without Lean')
    opts=args.parse_args()
    if not (opts.logs or opts.files or opts.oracle_only):
        subprocess.run([sys.executable, '-B', 'tools/verify_aux.py', 'intervals'],
                       cwd=project, check=True)
        return
    independent()
    if opts.oracle_only:return
    for i,key in enumerate(checks):
        file=opts.files[i] if opts.files else opts.logs/(key+'.log')
        check_log(key,file.read_text())
    print('All five runtime checks passed.')

if __name__=='__main__':main()
