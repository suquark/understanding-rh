"""Projection, reuse of a residue across tasks and failure at a boundary."""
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

# A sector is selected only after a solution of the finite tests has been chosen.
# Two rates x and 1-x on [0,1] cannot both be at most 1/3.
def fail(rows,level):
    data=[[-1,0],[1,1]]+[[s,level-t] for s,t in rows]
    return all(c>=0 for c, in project(data))
for t in [F(i,24) for i in range(25)]:
    assert fail([],t)
    assert fail([(1,0)],t) and fail([(-1,1)],t)
    assert fail([(1,0),(-1,1)],t)==(2*t>=1)
assert fail([(1,0),(-1,1)],F(1,2))
assert not fail([(1,0),(-1,1)],F(1,3))
print("The common-column test includes the weak failure boundary.")

# At a fixed format and placement, local columns remember the task and
# rational coefficients. Residue columns are shared by all lifts.
def local_key(task,p,table):
    return task,p,table
def residue_key(p,table):
    return p,red(table,p)
assert local_key(1,3,A)!=local_key(1,3,B)
assert local_key(1,3,A)!=local_key(2,3,A)
assert residue_key(3,A)==residue_key(3,B)
assert residue_key(2,A)!=residue_key(2,B)

# A sum before reduction, and its preferred lift, at sites a unit apart.
from math import prod
U,V=(1,0,0,2),(1,0,0,0)
assert red(U,2)==V
for p in (2,3,5):
    for u,v in ((U,V), (A,B), ((1,p,1,-p),(1,0,1,0))):
        if red(u,p)!=red(v,p):
            continue
        for r in range(1,6):
            power=lambda x: [prod(xs) for xs in product(x,repeat=r)]
            diff=[x-y for x,y in zip(power(u),power(v))]
            a,w=2,1
            rate=r*a*w
            assert len(diff)<=2**(a*r) and all(x%p==0 for x in diff)
            assert 2**(a*r*w)<=p**rate

# Keep the same price x(T) and include every sector's weak failure in one batch.
# Prices are in bits. The base is x(T) + a fixed price. Offsets below are
# the remaining scores and reference costs after division by the number of copies.
# Model x(U) = a*x(T)+b on the example interval 0 <= x(T) <= 1.
def failures(data,n):
    rows=[]
    for a,b,copies,offset in data:
        rows.append((F(a,copies)-1,F(b,copies)+offset))
    return fail(rows,16*n)
for n in (1,2,4):
    for copies in (1,2,9):
        for gap in (F(0),F(1,5),F(1,2),F(4,5),F(3)):
            left=(2*copies,16*n*copies,copies,-gap)
            right=(0,16*n*copies,copies,1-gap)
            assert failures([left],n) and failures([right],n)
            assert failures([left,right],n)==(gap>=F(1,2))
            assert failures([right,left,left],n)==(gap>=F(1,2))
assert failures([],1)
print("Repeated prices, arbitrary copy numbers and the simultaneous upper tests checked.")
