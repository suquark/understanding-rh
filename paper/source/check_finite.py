"""Projection, reuse of a residue within one task and failure at a boundary."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as Q
from fractions import Fraction as F
from itertools import product

# A row [a_1,...,a_n,c] encodes a.x <= c. Eliminate the last variable.
def project(rows):
    def drop(a):
        return a[:-2]+a[-1:]
    def combine(u,v):
        return drop([u[-2]*b - v[-2]*a for a,b in zip(u,v)])
    return ([drop(a) for a in rows if a[-2]==0]+
            [combine(u,v) for u in rows if u[-2]>0 for v in rows if v[-2]<0])

e=Q(1,4)
rows=[[-1,0,1,0,e],[0,1,0,-1,e],[0,0,-1,1,e]]
assert project(project(rows))==[[-1,1,3*e]]
y=Q(33,10)
assert y-2*e==Q(28,10)>e and y+1+e==Q(455,100)
A=(1,1,1,1)
B=(1,1,1,4)
def red(a,p):
    return tuple(t%p for t in a)
assert red(A,3)==red(B,3) and red(A,2)!=red(B,2)
pool=[(A,3),(B,5)]
def bound(a,p,pool):
    return min(t for b,t in pool if red(b,p)==red(a,p))
assert 4<5+Q(1,2) and not 4<bound(B,3,pool)+Q(1,2)
for p in [2,3,5]:
    for a,n,t in product([A,B],range(1,5),range(10)):
        assert (t<Q(bound(a,p,pool),n)+Q(1,2))==all(t<Q(h,n)+Q(1,2) for b,h in pool if red(a,p)==red(b,p))

# The least possible maximum of the two main rows is at the feasible
# point nearest 1/2. Compare it to the interval returned by elimination.
for m in range(13):
    bound=F(m,12)
    u=min(bound,F(1,2))
    for target in range(25):
        overlaps=1-F(target,24) <= min(bound,F(target,24))
        assert overlaps == (max(24*u,24*(1-u))<=target)

def bounds(cap):
    return max(0,1-F(15,24)),min(cap,F(15,24))
assert bounds(1)==(F(3,8),F(5,8))
assert bounds(F(1,3))[0]>bounds(F(1,3))[1]
assert max(24*F(1,3),24*(1-F(1,3)))==16

assert bounds(F(3,8)) == (F(3,8),F(3,8))
# For all these examples the same batch of inequalities (including the
# failure event) is eliminated before checking whether a solution exists.
for cap,target in product([F(i,24) for i in range(25)],range(25)):
    closed = [[-1,0],[1,cap],[24,target],[-24,target-24]]
    assert all(c>=0 for c, in project(closed)) == (1-F(target,24)<=min(cap,F(target,24)))
# Local variables can be negative. A single lower or upper bound alone
# leaves no condition after its variable is eliminated.
assert project([[1,-2]]) == [] and project([[-1,-2]]) == []
assert project([[0,-1],[1,-2]]) == [[-1]]

# Worst-case endpoint, row and comparison errors. The full comparison
# uses 4 delta, while each separate residue comparison uses 3r.
for r in [F(1,33),F(1,1024),F(5,16)]:
    for de,dy in product((-r,0,r),repeat=2):
        y = F(17,3)
        yhat = y+dy
        ehat = y+r/2+de
        assert ehat <= yhat+5*r/2 < yhat+3*r
        ahat = y+r+de
        assert ahat <= yhat+3*r < yhat+4*r
        high = y-r
        assert yhat+4*r <= y+5*r == high+6*r
print("Weak boundary tests and independent 3r and 4 delta rounding margins verified.")

# Within one task, a repeated reduction means a single variable. Different
# tasks have different variables, even at the same prime.
def local_key(task,p,table):
    return task,p,red(table,p)
assert local_key(1,3,A)==local_key(1,3,B)
assert local_key(1,3,A)!=local_key(2,3,B)
assert local_key(1,2,A)!=local_key(1,2,B)

# Failure of every row means x<=copies*(endpoint-offset-3*r).
# The variable below is a geometric residue price, hence nonnegative.
def failure(bounds,rows,r):
    constraints = [[-1,0]]+[[1,b] for b in bounds]
    caps = [n*(endpoint-offset-3*r) for n,offset,endpoint in rows]
    constraints.extend([[1,y] for y in caps])
    hi = min(bounds+caps)
    assert (hi>=0) == all(c>=0 for c, in project(constraints))
    return (F(0),hi) if hi>=0 else None

for r in (F(1,10),F(1,2)):
    assert failure([F(5),F(3)],[],r) == (0,3)
    assert failure([F(5)],[(1,0,4)],r) == (0,4-3*r)
    assert failure([F(5)],[(1,0,3*r)],r) == (0,0)
    assert failure([F(5)],[(1,0,3*r-r/10)],r) is None
    for n in (1,2,4):
        for a,b in product(range(9),repeat=2):
            bounds = [F(a,4),F(b,4)]
            shift = -F(1,3)
            target = min(bounds)/n+shift+5*r/2
            assert target < min(bounds)/n+shift+3*r
            assert all(target < x/n+shift+3*r for x in bounds)
            for rows in ([(1,1,1)],[(2,2,2)],[(n,0,9),(2,2,2)]):
                assert failure(bounds,rows,r) is None
                assert failure(bounds+[F(0)],rows,r) is None
print("Shared reductions and the new simultaneous residue failure test agree.")
