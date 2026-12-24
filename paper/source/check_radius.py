"""Finite tests for the cost of copying a common index.

Selections and support functions are tested with exact arithmetic.
The Euclidean lengths and angular calculation are separate diagnostics.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import atan2, cos, dist, isclose, pi, sin
from pathlib import Path

if not __debug__:
    raise SystemExit('Run Python without -O.')

def sources():
    root = Path(__file__).resolve().parent
    for name, items in {
        'labels': (r'\label{eq:wire-width-step}',r'W(K_u)-W(K_t)=W(\{a(t),b,a(u)\})-|a(t)-b|',
                   r'\label{eq:finlabels}',r'\eqref{eq:fincopy-price}',
                   r'\frac{\logq}{2R}\sum_{x\inS}|x|^2',r'OC+CD-OB-BD=9+10-5-4=10'),
        'copy': (r'\label{eq:fincopy-price}',r't^{B-F}C(t^E)',r'\degC(t^d)+B',
                 r'(i+j-k)^2=(i^2-2ik)+(j^2+2ij)+(k^2-2jk)',
                 r'E=(M-1-h)+(M-1-u)+v+g=2(M-1)',r'L=4M',
                 r'F=(-h^2-2hu)+2hv+g^2=(g-h)^2=0',r'p(D_A(4M))-|a-b|\logM'),
        'profiles': (r'\label{eq:all-shifts}',r'\label{lem:radial}',r'\eqref{eq:squeeze}',r'\eqref{eq:wire-shift}'),
        'verification': (r'PlanarPrice.integer\_test',r'PlanarPrice.pair',
                         r'Frame.increment',r'Frame.chain',r'finite\_hinge\_bounds'),
    }.items():
        text=''.join((root/(name+'.tex')).read_text().split())
        for key in items:
            assert key in text,(name,key)
    order=(root/'paper.tex').read_text()
    parts=[r'\input{'+k+'}' for k in ('copy','labels','regular','k8sectors','profiles','k8masks')]
    assert sorted(parts,key=order.index)==parts
    print('References and order checked.')

def factors(L,b):
    # terms in X^i z^j
    d={(0,0):1}
    for k in range(L):
        if k == b:
            continue
        a=Counter()
        for (i,j),c in d.items():
            a[i+1,j]+=c
            a[i,j+k]-=c
        d={ij:c for ij,c in a.items() if c}
    return d

def evaluation(d,e,p):
    v=Counter()
    for (i,j),c in d.items():
        v[i*e+j]+=c
    return {k:a%p for k,a in v.items() if a%p}

def kernel():
    count=0
    for L in range(1,18):
        for b in range(L):
            d=factors(L,b)
            for p,e in product((2,3,5,7),range(L)):
                a=evaluation(d,e,p)
                assert bool(a)==(b==e)
                if a:
                    assert max(a)==sum(max(b,j) for j in range(L) if j!=b)
                    assert min(a)==sum(min(b,j) for j in range(L) if j!=b)
                count+=1
    return count

def powers():
    # Aggregate degrees first at the sites, then select one total.
    cp=0
    for p in (2,3,5):
        L,b=4,2
        d=factors(L,b)
        for w in product([x for x in product((0,1),repeat=3)],repeat=2):
            deg=2*sum(max(b,j) for j in range(L) if j!=b)
            costs=Counter()
            for ((i,e),a),((j,f),b2) in product(d.items(),repeat=2):
                costs[(e+f+i*w[0][0]+j*w[1][0],i*w[0][1]+j*w[1][1],i*w[0][2]+j*w[1][2])]+=a*b2
            c=sum(v for t,v in costs.items() if sum(t)==deg)%p
            assert c==int(all(sum(r)==b for r in w))
            cp+=1
    return cp

def three_sites():
    a=b=false=0
    for M in range(1,15):
        pairs=Counter()
        for i,j,k in product(range(M),range(M),range(2*M)):
            f=(i*i-2*i*k)+(j*j+2*j*i)+(k*k-2*k*j)
            assert f==(i+j-k)**2
            a+=1
            if not f:
                assert (i,k-i)==(k-j,j)==(i,j)
                pairs[i,j]+=1
        assert pairs==Counter(product(range(M),repeat=2))
        outputs=Counter()
        for h,u,v,g in product(range(M),repeat=4):
            e=M-1-h+M-1-u+v+g
            assert 0<=e<4*M
            f=-h*h-2*h*u+2*h*v+g*g
            b+=1
            if e==2*(M-1):
                assert f==(g-h)**2
                if f and f%2==0:
                    false+=1
                if not f:
                    assert h==g and u==v
                    outputs[h,u]+=1
        assert outputs==pairs
    assert false>0
    print('Triangle triples, copy trials, false positives mod two',a,b,false)

def subdivision():
    # Coordinates put the point of contact on y=0. Check the projected
    # increments with all integer directions in a small box.
    pts=tuple(product(range(4),range(1,4)))
    t0=0
    count=checks=0
    for n in range(4):
        for upper in combinations(pts,n):
            old=upper+((0,0),(-1,0))
            times={t0,5}
            for (x,y),(a,b) in combinations(upper,2):
                if y==b: continue
                t=F(x*b-a*y,b-y)
                if t0<t<5: times.add(t)
            times=sorted(times)
            total=0
            for t,u in zip(times,times[1:]):
                def slope(x,z):
                    return F(x[0]-z,x[1])
                mid=F(t+u,2)
                b=max(upper,key=lambda x:slope(x,mid),default=(0,0))
                assert all(slope(x,z)<=slope(b,z) for x in upper for z in (t,u))
                left=(t,0)
                right=(u,0)
                for p,q in product(range(-2,3),repeat=2):
                    def H(pts):
                        return max(p*x+q*y for x,y in pts)
                    assert H(old+(right,))-H(old+(left,))==H((left,b,right))-H((left,b))
                    checks+=1
                cost=(dist(left,right)+dist(b,right)-dist(left,b))/2
                assert isclose(width(old+(right,))-width(old+(left,)),cost,abs_tol=1e-12)
                total+=cost
                count+=1
            assert isclose(width(old+((5,0),))-width(old),total,abs_tol=1e-12)
    print('Linear pieces and exact support increments',count,checks)

def hull(S):
    pts=sorted(set(S))
    def half(seq):
        H=[]
        for p in seq:
            while len(H)>=2:
                a,b=H[-2:]
                if (b[0]-a[0])*(p[1]-a[1])>(b[1]-a[1])*(p[0]-a[0]):
                    break
                H.pop()
            H.append(p)
        return H
    if len(pts)==1:
        return pts
    return half(pts)[:-1]+half(pts[::-1])[:-1]

def width(S):
    h=hull(S)
    return sum(dist(a,b) for a,b in zip(h,h[1:]+h[:1]))/2

def angular(S):
    # The maximizing site is constant between successive equality directions.
    cuts={0.0,2*pi}
    for (x,y),(u,v) in combinations(S,2):
        theta=atan2(u-x,y-v)%pi
        cuts.update((theta,theta+pi))
    order=sorted(cuts)
    value=0.0
    for a,b in zip(order,order[1:]):
        t=(a+b)/2
        x,y=max(S,key=lambda p:p[0]*cos(t)+p[1]*sin(t))
        value+=x*(sin(b)-sin(a))+y*(cos(a)-cos(b))
    return value/2

def widths():
    pts=tuple(product(range(-1,2),repeat=2))
    tested=0
    for size in range(1,len(pts)+1):
        for S in combinations(pts,size):
            assert isclose(angular(S),width(S),abs_tol=1e-12)
            for R in (1,2,5,16):
                z,w=(R,0),(-R,0)
                gain=width(S+(z,w))-2*R
                singles=sum((dist(x,z)+dist(x,w))/2-R for x in S)
                upper=sum(x*x+y*y for x,y in S)/(2*R)
                assert -1e-12<=gain<=singles+1e-12<=upper+2e-12
                tested+=1
    print('Support integrals, half-perimeters and endpoints',tested//4,tested)

if __name__=='__main__':
    sources()
    print('Formal polynomial evaluations, tests on powers',kernel(),powers())
    three_sites()
    subdivision()
    widths()
