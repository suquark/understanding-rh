"""Residuals, interpolation, coefficient projection and digit budgets."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from math import factorial as fact, sqrt, comb
from itertools import product

def remainder(old, requested, certificates):
    covered = max([old] + [min(level, old + tag) for tag, level in certificates])
    return covered, max(0, requested - covered)

assert remainder(2, 7, [(3, 6)]) == (5, 2)
# The old value, the profile height and the tag can each be decisive.
assert remainder(2, 7, [(3, 1)]) == (2, 5)
assert remainder(2, 7, [(3, 4)]) == (4, 3)
assert remainder(2, 7, [(3, 6), (6, 9)]) == (8, 0)
# With several alternatives compare with the best separate residual.
for base in range(6):
    for desired in range(10):
        for tag in range(6):
            for level in range(10):
                choices = [(tag, level), (3, 6)]
                alternatives = [max(0, desired - base)]
                for a, l in choices:
                    alternatives.append(max(0, desired - l, desired - base - a))
                assert remainder(base, desired, choices)[1] == min(alternatives)
print("Residual at the sample point and 3,600 profile comparisons passed.")

# One Lagrange interpolation at the reciprocal nodes for the tuple (1,0).
nodes = [F(1), F(1,2), F(1,3)]
polynomial = [(1+2*t)*(1-5*t) for t in nodes]
assert polynomial == [-12,-3,F(-10,9)]
weights = [F(1,2),F(-4),F(9,2)]
assert [sum(w*t**d for w,t in zip(weights,nodes)) for d in range(3)] == [1,0,0]
assert sum(w*v for w,v in zip(weights,polynomial)) == 1

assert (3/sqrt(10)-2/sqrt(5))/2>1/100
assert 34==20+14 and (34-(24+20+15))//25==-1

for v in [0,1,2,3,4,100]:
    assert (1250*v+165000)*F(11,10000)-v-3*11-12 > 11

def add(A,B):
    return tuple(x+y for x,y in zip(A,B))
def sub(A,B):
    return tuple(x-y for x,y in zip(A,B))
def mul(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
I=(1,0,0,1)
from random import Random
rng=Random(20261217)
for _ in range(200):
    R,A=[tuple(rng.randrange(-20,21) for _ in range(4)) for _ in range(2)]
    C=sub(R,A)
    assert sub(mul(mul(sub(I,A),add(I,R)),sub(I,C)),I)==sub(tuple(-x for x in mul(C,C)),mul(mul(A,R),sub(I,C)))
D=(0,0,0,1)
H=(0,0,1,0)
T=add(H,D)
assert add(mul(D,D),mul(H,T))==D
assert [d for d in [1,2,3] if d<=2<2*d]==[2]

# H followed by D' survives at degree two, and H followed by H vanishes.
H=((0,0),(1,0))
D=((0,0),(0,1))
def mat(A,B):
    return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in zip(*B)) for row in A)
assert mat(D,H)==H and mat(H,H)==mat(H,D)==((0,0),(0,0))
assert [n<=2<2*n for n in (1,2)]==[False,True]
assert [F(2,m) for m in (2,4)]==[F(1),F(1,2)]

# The interpolation charge decreases for larger m and, at m=128D, for larger D>=1.
assert 3*(2+F(1,100))/128+F(1,100)<F(1,12)
assert F(10,33)<1
# e < 11/4 by the series through 4 and geometric tail from 5.
assert sum(F(1,fact(j)) for j in range(5))+F(6,5*fact(5))<F(11,4)
assert F(11,4)**13 < 1000003 and F(11,12)*13>7+F(1,128)
