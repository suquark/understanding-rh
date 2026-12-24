"""Rational implementations of static truncation and finite greedy choice, with small tests."""
if not __debug__:raise SystemExit('Run without -O')
from fractions import Fraction as F
from math import log
from functools import lru_cache
from bisect import bisect_left
from math import isqrt

def prime(n):return n>=2 and not any(n%d==0 for d in range(2,isqrt(n)+1))

def rational_log_unit(y,terms):
    # y in [1,2]. All terms of twice the series for atanh z are nonnegative.
    assert 1<=y<=2
    z=(y-1)/(y+1)
    low=2*sum((z**k/k for k in range(1,2*terms,2)),F(0))
    error=2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return low,low+error

@lru_cache(None)
def bounds(y,eps):
    y=F(y)
    assert y>=1
    k=y.numerator.bit_length()-y.denominator.bit_length()
    if y<2**k:k-=1
    n=1
    while True:
        a,b=rational_log_unit(y/2**k,n)
        c,d=rational_log_unit(F(2),n)
        l,r=a+k*c,b+k*d
        if r-l<eps:return l,r
        n*=2

def down(l,r,bits,eps):
    m=1<<bits
    x=F((m*l).numerator//(m*l).denominator,m)
    assert 0<=x<=l<=r and r-x<=eps
    return x

def left_weights(z,j,eps):
    # W(x) = max(0,1-|x|/log 2), with the argument log z + j log 2.
    if j not in (-1,0):return F(0)
    a,b=bounds(z,eps/64); c,d=bounds(F(2),eps/64)
    l,r=max(F(0),a/d),min(F(1),b/c)
    if j==0:l,r=1-r,1-l
    return down(l,r,12,eps)

class Totals:
    """Each pending factor scales a whole part of the sorted mark list."""
    def __init__(self,n):
        m=1<<(n-1).bit_length()
        self.m=m
        self.a=[0]*m+[1]*n+[0]*(m-n)
        self.b=[F(1)]*(2*m)
        for k in reversed(range(1,m)):self.a[k]=self.a[2*k]+self.a[2*k+1]
    def apply(self,L,R,f=F(1),k=1,l=0,r=None):
        if r is None:r=self.m
        if R<=l or r<=L:return 0
        if L<=l and r<=R:
            self.b[k]*=f
            self.a[k]*=f
            return self.a[k]
        for c in [2*k,2*k+1]:
            self.b[c]*=self.b[k]
            self.a[c]*=self.b[k]
        self.b[k]=F(1)
        h=(l+r)//2
        y=self.apply(L,R,f,2*k,l,h)+self.apply(L,R,f,2*k+1,h,r)
        self.a[k]=self.a[2*k]+self.a[2*k+1]
        return y

def by_intervals(t,X,C,lam,E,ps,zi,w):
    from bisect import bisect_right
    weights=Totals(len(E))
    js=range(-t,t)
    active=0
    for i in range(C):
        scores=[F(0)]*(2*t)
        pieces=[]
        for j in js:
            for p in ps:
                l,r=[bisect_right(E,F(2)**j*z*X/p) for z in zi[i:i+2]]
                if l==r:continue
                pieces.append((l,r,j,p))
                scores[j+t]+=w[p]*weights.apply(l,r)
        pieces.sort()
        assert all(a[1]<=b[0] for a,b in zip(pieces,pieces[1:]))
        best=js[scores.index(max(scores))]
        for l,r,j,p in pieces:
            active+=1
            x=lam*w[p]*(left_weights(zi[i],j,F(1,4*t*C))-(j==best))
            weights.apply(l,r,1+x)
        yield best,scores,weights.a[1]
    assert active<=C*2*t*len(ps)
    print(f'interval updates: {active}, exact agreement with all dense scores and totals')

def sample(t,X,C,lam):
    b=2**t
    assert X*b*b<C
    U=X*b*b; eps=F(1,4*t*C)
    ps=[p for p in range(2,U+1) if prime(p)]
    js=list(range(-t,t))
    zi=[1+F(i,C) for i in range(C+1)]
    E={F(1,b),F(b)}
    for j in js:
        for z in zi:
            for p in ps:
                a=F(2)**j*z*X/p
                if F(1,b)<=a<=b:E.add(a)
    E=sorted(E);L=len(E)
    assert L<=4*t*C*U+2
    table=[[[None]*L for j in js] for i in range(C)]
    for m,s in enumerate(E):
        for p in ps:
            x=s*p/X
            if not F(1,b)<x<=b:continue
            j=next(j for j in js if F(2)**j<x<=F(2)**(j+1))
            i=bisect_left(zi,x/F(2)**j)-1
            assert 0<=i<C and table[i][j+t][m] is None
            table[i][j+t][m]=p
    w={p:F(p-1,p*p)*down(*bounds(p,eps/32),12,eps) for p in ps}
    w[None]=F(0)
    steps=by_intervals(t,X,C,lam,E,ps,zi,w)
    Q=[F(1)]*L
    errors=[F(0)]*L
    choices=[]; ties=0
    M=max(w.values());assert lam*M<=F(1,2)
    for i in range(C):
        a=[left_weights(zi[i],j,eps) for j in js]
        assert sum(a)<=1
        rows=[[w[p] for p in row] for row in table[i]]
        values=[sum(x*y for x,y in zip(Q,row)) for row in rows]
        k=values.index(max(values))
        ties+=values.count(values[k])>1
        assert all(x<values[k] for x in values[:k])
        choices.append(js[k])
        old=sum(Q)
        for m in range(L):
            dev=sum(a[j]*rows[j][m] for j in range(len(js)))-rows[k][m]
            assert -M<=dev<=M
            Q[m]*=1+lam*dev
            errors[m]+=dev
        assert min(Q)>0 and sum(Q)<=old
        assert next(steps)==(js[k],values,sum(Q))
    assert next(steps,None) is None
    # Every cell vector is constant on the left-open/right-closed mark pieces.
    high=0.0
    for m,end in enumerate(E):
        samples=[end] if not m else [end,(E[m-1]+end)/2]
        for s in samples:
            weighted=0.;chosen=0.
            for p in ps:
                x=s*p/X
                if not F(1,b)<x<=b:continue
                j=next(j for j in js if F(2)**j<x<=F(2)**(j+1))
                i=bisect_left(zi,x/F(2)**j)-1
                assert table[i][j+t][m]==p
                mass=(p-1)*log(p)/(p*p)
                weighted+=mass*max(0,1-abs(log(float(x))/log(2)))
                chosen+=mass*(j==choices[i])
            # These floating checks supplement the exact endpoint and total-mass tests.
            assert float(lam*errors[m])<=log(L)+2*C*float(lam*M)**2+1e-12
            assert weighted-chosen<=float(errors[m])+4*U*float(M*eps)+1e-10
            high=max(high,weighted-chosen)
    print(f'greedy t={t}, X={X}, C={C}: {L} marks, {2*L-1} probes, {ties} maximizing ties; max excess {high:.7f}')

def two_mark_example():
    rows=[[F(1,2),F(0)],[F(0),F(1,2)]]
    weights=[F(1),F(1)]
    for wanted in (0,1):
        vals=[sum(w*a for w,a in zip(weights,row)) for row in rows]
        chosen=vals.index(max(vals))
        assert chosen==wanted
        weights=[w*(1+F(1,4)-a) for w,a in zip(weights,rows[chosen])]
        if not wanted:assert weights==[F(3,4),F(5,4)]
    assert vals==[F(3,8),F(5,8)] and weights==[F(15,16)]*2
    print('rational example with initial tie and reversed second choice passed')

def atomic_windows():
    from fractions import Fraction as F
    # Positive rationals encode log positions. A(log y) = 1[y < d].
    count=0
    for t in (1,2,4):
        for C in (2,3,7):
            cells=[(F(2)**j*(1+F(i,C)),F(2)**j*(1+F(i+1,C)))
                   for j in range(-t,t) for i in range(C)]
            assert all(l[1]==r[0] for l,r in zip(cells,cells[1:]))
            ends={z for p in cells for z in p}
            samples=ends|{(l+r)/2 for l,r in cells}
            for d in samples|{2*v for v in samples}:
                A=lambda y:int(y<d)
                W=lambda y:A(y)-A(2*y)
                for i in range(C):
                    assert sum(W(l) for l,r in cells[i::C])<=1
                paid=0
                for l,r in cells:
                    step=A(2*l)-A(2*r)
                    assert step>=0 and max(W(r),W((l+r)/2))-W(l)<=step
                    paid+=step
                assert paid<=1
                count+=1
    print('Endpoint jumps, one-sided atom estimates and total drops:',count)

if __name__=='__main__':
    atomic_windows()
    two_mark_example()
    sample(1,5,32,F(1))
    sample(1,12,64,F(1,4))
    sample(2,2,48,F(1,2))
