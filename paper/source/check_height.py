"""The rational scaling test and the finite recursion for local prices."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction
from itertools import product

def bounds():
    # Compare the bounded v-adic order against the two rational tests.
    count=0
    for v,L,N,B in product((2,3,5,17,251),(6,7,10),(2,8,9),range(1,5)):
        bound=2**(2*N*B)
        for norm in [Fraction(0)]+[Fraction(v)**(-i) for i in range(50)]:
            k=0
            while v**(k+1)<=bound and v**(k+1)*norm<=1:
                k+=1
            assert k<=2*N*B and v**k<=bound and v**k*norm<=1
            if v**(k+1)<=bound: assert v**(k+1)*norm>1
            factor=Fraction(v)**(k-L)
            assert factor*norm<=Fraction(2)**(-L) and factor<=bound
            if v==3 and norm==Fraction(1,27) and bound>=27: assert k==3
            count+=1
    return count

def local():
    """Check every legal exchange in a small nontrivial table.

    U1=X=diag(1,2), U2=X^2, U3=2X, U4=U3^2, two sites at
    distance 1/log 2. Take v=2, lambda=1/log 2. All logs below
    are integer multiples of h. Sums are U3=U1+U1 and
    U4=4 U2, or U1=U3-U1 (with the minus sign a unit at 2).
    """
    count=0
    closed=0
    for Q in (1,3,4):
        b=[0,0,-Q,-2*Q]
        H=[Q,2*Q,Q,2*Q]
        e=[tuple(int(i==j) for j in range(4)) for i in range(4)]
        def dot(u,v): return sum(x*y for x,y in zip(u,v))
        def sub(u,v): return tuple(x-y for x,y in zip(u,v))
        def phi(a): return sum((z-4+x)*x for z,x in zip(b,a))
        for a in product(range(9),repeat=4):
            count+=1
            p=[x+2*(y-2) for x,y in zip(b,a)]
            def nextcost(u):
                after=tuple(x+y for x,y in zip(a,u))
                assert min(after)>=0
                diff=phi(after)-phi(a)+1
                assert diff==dot(p,u)+dot(u,u)+1
                return diff
            assert phi(tuple(x+y for x,y in zip(a,e[0])))-phi(a)==p[0]+1
            if any(nextcost(e[i])-b[i]<=0 for i in range(4)): continue
            assert min(a)>=2
            if any(nextcost(tuple(-x for x in e[i]))+b[i]+H[i]<=0 for i in range(4)): continue
            assert all(0<=j-2<=H[i]//2+1 and b[i]<=p[i]<b[i]+H[i]+2 for i,j in enumerate(a))
            done=False
            for i,t in [(1,0),(3,2)]:
                u=sub(tuple(2*x for x in e[t]),e[i])
                if min(nextcost(u),nextcost(tuple(-x for x in u)))<=0:done=True
                else:assert abs(p[i]-2*p[t])<6
            for i,src,cost in [(2,[0,0],Q),(3,[1],0),(0,[2,0],Q)]:
                if max(nextcost(sub(e[t],e[i])) for t in src)+cost<=0:done=True
                else:assert p[i]<max(p[t] for t in src)+cost+3
            if not done:closed+=1
    assert closed
    return count,closed

print('rational scaling bounds',bounds())
print('multi-indices and no permissible decrease',*local())

from fractions import Fraction as F

for Q in range(1,32):
    step=F(1,Q)
    for L in range(9):
        for b in (F(-5,3),0,4):
            allowed=[]
            for a in range(2,5+L*Q):
                p=b+2*step*(a-2)
                if p<b+L+2*step:
                    allowed.append(a-2)
            assert allowed==list(range((L*Q+1)//2+1))
            assert all(j<=L*Q//2+1 for j in allowed)
            if L==2 and Q==7: assert allowed==list(range(8))

def test_profile():
    # A finite set of lift pairs (exp H, exp b). Include zero, exact and partial lifts.
    # exp(max_s(s+min H)) equals max over the finite log-error breakpoints.
    # The second calculation takes the supremum as z approaches each next log-height from below.
    entries=[(F(hh),F(2)**k) for hh in (1,2,3,4) for k in (-3,-2,-1,0,1)]
    n=0
    for pair in product(entries,repeat=2):
        row=[(F(0),F(1)),(F(5),F(0))]+list(pair)
        first=max(s*min(h for h,b in row if b<s) for _,s in row if s)
        second=max(z*min(b for h,b in row if h<z) for z,_ in row if z)
        assert first==second
        n+=1
    print(n,"finite profiles checked with both threshold conventions.")

test_profile()
