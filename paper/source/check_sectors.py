"""Coefficient matrix, readable sums and reference costs."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as Q
from fractions import Fraction as F
from math import comb, ceil, log, log1p, expm1
from itertools import product

def coefficient(n,d,z):
    return 0 if d>n else comb(n,d)*z**(n-d)
def matrix(x,y):
    return [[coefficient(i,d,x)*coefficient(3-i,1-d,y) for i in range(4)] for d in [1,0]]
assert matrix(3,1) == [[0,1,6,27],[3,6,9,0]]
assert matrix(3,2)[0][2] == 12

# Sums in Section 7.3. Preserve their common value over small prime fields.
for p in [2, 3, 5]:
    for y1, y2, x2 in product(range(p),repeat=3):
        x1 = (y1+y2-x2)%p
        assert (x1+x2)%p == (y1+y2)%p
# Both old minima and the requested power use the very same shift.
for x in (Q(i,30) for i in range(-90,91)):
    c = ((1+5*x,2),(4-x,5))
    m = [min(s) for s in c]
    h = (max(0,5*x-1),max(0,-1-x))
    H = sum(h)
    assert [v+H for v in m] == [1+5*x+h[1],4-x+h[0]]
    assert max(0,4*x-max(m)) == max(0,4*x+H-max(v+H for v in m))
    if x == 1:
        assert m == [2,3] and H == 4 and 4*x+H == 8
# Give repeated intercepts distinct lower values without losing the gap.
for n in range(1,5):
    eps = Q(1,5)
    for b in product(range(-1,2), repeat=n):
        order = sorted(range(n), key=lambda i:(b[i],i))
        low = [b[i] - eps*(n-order.index(i))/(n+1) for i in range(n)]
        assert all(b[i]-eps < low[i] < b[i] for i in range(n))
        assert all(low[i] < low[j] for i,j in zip(order,order[1:]))
        assert min(b)-eps <= min(low) <= min(b)
# The charge for enlarging each row equals the reference increase.
for n in range(1,5):
    for c in product(range(-2,3),repeat=n+1):
        f0 = c[0]
        F = list(c)
        def reference():
            # The same row terms are subtracted at every step.
            return sum(F)-min(F)
        start = reference()
        gain = 0
        for j in range(1,n+1):
            before = reference()
            b = min(F[:j]+F[j+1:])
            cost = max(0,f0-max(F[j],b))
            F[j] = max(f0,F[j])
            assert reference()-before == cost
            gain += cost
        assert sum(F[1:]) == start+gain
        for g in range(-3,4):
            assert max(0,f0-min(g,min(c[1:]))) == f0-min(c)+max(0,min(c)-g)
print("Common sums, simultaneous shifts and the reference pressure check out.")

def sector(d1, d2, j):
    return comb(j, d1) * 3**max(0, j-d1) * comb(3-j,d2)
matrix = [[sector(i,1-i,j) for j in range(4)] for i in (1,0)]
assert matrix == [[0,1,6,27],[3,6,9,0]]
assert [[x%5 for x in row] for row in matrix] == [[0,1,1,2],[3,1,4,0]]

count = 0
for r in (1,2,4,128):
    for d in [-Q(1,200),0,Q(r,4),Q(r,2),Q(3*r,4),Q(99*r,100)]:
        B = Q(3)
        pairs = [(r,2),(d,1)] if d<0 else [(r,2)] if 2*d<=r else [(d,1),(r-d,1)]
        samples = [Q(k,2) for k in range(-10,11)]
        for root in (2*B/r,B/(r-d),B/d if d else 0):
            samples.extend(root+Q(i,100) for i in (-1,0,1))
        for s in samples:
            f=(d+Q(1,100))*s-B
            g=f-r*s+2*B
            c=s/100
            assert max(f,g)-g == max(0,r*s-2*B)
            assert f-min(f,g,c) == sum(max(0,a*s-b*B) for a,b in pairs)
            count += 1
for z in [1e-12,1e-4,1,3,100]:
    for e in [0.05,0.001,1e-6]:
        n=max(1,ceil(z/e))
        w=n*log1p(z/n)
        for x in (z,z*(1+e)):
            assert -1e-12 <= log(-expm1(-x))-log(-expm1(-w)) <= 2*e+1e-12
print('Two-clause and three-clause masks:',count,'exact tests and 30 enclosure checks OK')
for values in product(range(5),repeat=4):
    assert max(sum(values)-v for v in values) == sum(values)-min(values)
for s,r in product(range(-20,21),repeat=2):
    assert min(max(0,s),max(0,r)) <= max(0,Q(s+r,2))

# Integral splits on an entire table. Verify all endpoints and reductions.
for T,N in product(range(1,7),range(1,6)):
    modulus=2*T*N
    entries=set()
    for x in range(-T,T+1):
        pairs=[(u,x-u) for u in range(modulus)]
        assert all(a+b==x for a,b in pairs)
        residues={(a%modulus,b%modulus) for a,b in pairs}
        assert len(residues)==modulus and all((a+b-x)%modulus==0 for a,b in residues)
        entries.update(b for a,b in pairs)
    assert entries==set(range(-T-modulus+1,T+1))
    assert Q(len(entries),modulus)==1+Q(1,N)
assert 24*501+8<25000 and 25000<4**242
print("Integer alphabets, common modulus and half-perimeter bound OK")
