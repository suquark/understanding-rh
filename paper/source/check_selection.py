"""Independent rational checks for the prime grid, the common scale, and one shift vector."""
if not __debug__:raise SystemExit('Run without -O')
from bisect import bisect_left,bisect_right
from fractions import Fraction as F
from itertools import product
from math import prod,isqrt,log
from functools import lru_cache

def prime(n):
    return n>=2 and not any(n%d==0 for d in range(2,isqrt(n)+1))
def mesh(a,M,periods):
    return [F(a*(M+i)*2**k,M) for k in range(periods) for i in range(M)]+[F(a*2**periods)]
def scan(m,M,n):
    hist=[]
    for k in range(10): # Small examples, all first successes verified below.
        marks=mesh(M*2**k,M,n)
        assert len(marks)==n*M+1
        assert all(v.denominator==1 for v in marks)
        absent=0;failures=0
        for u,v in zip(marks,marks[1:]):
            l,d=int(u),int(v)
            ps=[p for p in range(l+1,d+1) if prime(p)]
            w=prod(ps)
            assert all(m*(p-1)*d>=(m-1)*p*p for p in ps)
            if not ps:absent+=1
            if l**((m-1)*d)*w**m<d**((m-1)*d):failures+=1
        hist.append((failures,absent))
        if not failures:
            assert all(x[0]>0 for x in hist[:-1])
            return int(marks[0]),hist
    raise AssertionError(hist)

def grids():
    for m,M,n,want in [(2,8,1,64),(3,8,1,256),(4,16,1,2048),(2,8,2,64)]:
        a,hist=scan(m,M,n)
        assert a==want
        print(f'first accepted toy grid m={m}, M={M}, octaves={n}: A={a}, failures={list(i for i,j in hist)}')
    M=8;q=F(M+1,M);a=mesh(M,M,2)
    cells=list(zip(a,a[1:]));ps=[n for n in range(8,33) if prime(n)]
    assert all(v/u<=q for u,v in cells)
    endpoints=sorted(set(a+[(u+v)/2 for u,v in cells]))
    count=right=left=empty=both=0
    for z in (F(1),q,1/q):
        for x,y in product(endpoints,repeat=2):
            if x>=y:continue
            u,v=x*z,y*z
            selected=[(l,d) for l,d in cells if x<=l and d<=y]
            assert prod(d/l for l,d in selected)*q**2>=v/u
            use=[p for l,d in selected for p in ps if l<p<=d]
            assigned={p for p in ps if u<=p*z<=v}
            counted={p for p in ps if u<p*z<=v}
            assert len(set(use))==len(use) and set(use)<=counted<=assigned
            if not selected:empty+=1
            if y in ps:
                right+=1
                assert y in counted
            if x in ps:
                left+=1
                assert x in assigned-counted
            if x in ps and y in ps:both+=1
            count+=1
    assert min(count,right,left,empty,both)>0
    for p in ps:
        targets=[(8,p),(p,32)]
        assert sum(a<=p<=b for a,b in targets)==2
        assert sum(a<p<=b for a,b in targets)==1
    print('Closed and half-open counts',count,'right',right,'left',left,'empty',empty,'both',both)

def sensors():
    total=0
    # Extreme values of all the intercept changes. Include the last
    # sample even for an uneven final spacing.
    for l,S,u,r in ((F(1),F(7,4),F(2),F(4)),(F(1),F(2),F(3),F(1)),
                    (F(4,5),F(9,5),F(9,4),F(1,2)),(F(1,4),F(7,10),F(1),F(3,4))):
        E=l*r/2
        xs=[S] if r==4 else [min(S,l+j*E) for j in range(-((l-S)//E)+1)]
        assert xs[-1]==S and all(a<b for a,b in zip(xs,xs[1:]))
        eta=F(1,127)
        k=eta/(4*(u*u+u+1))
        gamma=k*min(1,(l*r)**2)/16
        for offsets in product([0,gamma],repeat=len(xs)):
            lines=[(2*k*x,k*(u*u+1-x*x)+t+2*gamma*(x==S)) for t,x in zip(offsets,xs)]
            assert all(0<a<eta and 0<b<eta for a,b in lines)
            points={l,u,*xs}
            for (a,b),(c,d) in product(lines,repeat=2):
                if a>c and l<=(d-b)/(a-c)<=u: points.add((d-b)/(a-c))
            for s in points:
                values=[a*s+b for a,b in lines]
                assert max(values)<eta*(u+1)
                for j,(x,t,y) in enumerate(zip(xs,offsets,values)):
                    assert y==k*((s*s+u*u+1)-(s-x)**2)+t+2*gamma*(x==S)
                    if y!=max(values):continue
                    if s<=S:assert abs(s-x)<l*r
                    if s>=S:assert x==S
                    total+=1
    # Every gap between consecutive marks meets the width bound. Include
    # coincident fractions with different denominators and the two endpoints.
    for C,U,t in ((40,7,2),(13,9,1),(143,12,3)):
        M=32*C*U
        b=2**t
        table={F(1,b):(t,1), F(b):(0,1)}
        repeats=0
        for p in range(1,U+1):
            for j in range(3*t+1,5*t+1):
                for h in range(C,2*C+1):
                    point=F(h,p*2**j)
                    if F(1,b)<=point<=b:
                        repeats+=point in table
                        table[point]=(j,p)
        assert len(table)>2 and repeats
        ordered=sorted(table)
        for A,B in zip(ordered,ordered[1:]):
            j,p=table[A]
            k,q=table[B]
            D=2**max(j,k)*p*q
            assert (D*A).denominator==(D*B).denominator==1
            assert D*A<=2*C*U and D*(B-A)>=1
            assert B/(B-A)<=1+2*C*U<M
            if B>2*A:
                continue

            S=(A+B)/2;ell=(B-A)/8
            def W(x):return x/2-(S/ell)*abs(x-S)
            assert S-2*ell-A==B-S-2*ell>=(B/(4*M))
            assert W(S-ell)<0 and W(S+ell)<0
            assert all(W(x)>3*x/8 for x in (S-ell/16,S,S+ell/16))
            for px in (S-ell/16,S,S+ell/16):
                limit=1+ell/(64*S)
                for py in (px/limit,px*limit):
                    assert abs(py-S)<ell/12 and W(py)>3*py/8
            assert ((S+ell/16)/(S-ell/16))**128>=B/A
    print('maximizers at endpoints and intersections',total,'all mark gaps and the common output interval checked')

def exponents():
    C0=1<<152
    for J in (100000,100001,10**9,2**300):
        low=max(200,16*(J-1).bit_length())
        for t in (low,C0//2-1,C0//2,C0,C0+13):
            assert J<=2**min(t//16,301)
            u=J*t;H=20*u
            X=2*u+100*t;C=X+4*t;U=X+2*t
            M=5+C+U
            assert 1+u<M<=5*u and H-1-(2*J+101)*t>=M and H-1-(2*J+101)*t>X
            assert 4*M<32*u and 1+t+M<100*u
            assert C+t+1-100*u<=-3*u
            assert 1+u+M<120*u
            # Ratios M, U and repeated denominators in bits.
            assert max(u+C,C+U+2)<=M-3
            assert 11+(35*J+105)*t<36*u
            assert u>=16 and 2**16>36*16 and 2*(36*u)>36*(u+1)
            assert 2*u+C+2*(3*t-X)==-90*t
            assert U+(3*t-X)+t-C==2*t-X
    assert 2*F(1+4,32)==F(5,16)
    assert F(1,256)*2**14==64 and (64-1)*2-4>32
    print('actual-size inputs checked by exponents; no construction of 2^w')

if __name__=='__main__':
    grids();sensors();exponents()
