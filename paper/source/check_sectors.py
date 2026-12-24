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

# All four rows can be varied independently. Only after substitution
# does the extra difference have no positive powers.
for p in [2, 3, 5]:
    for x1,x2,y1,y2 in product(range(p),repeat=4):
        diff=(y1+y2-x1-x2)%p
        assert (x1+x2+diff)%p==(y1+y2)%p
        if (y1+y2)%p==(x1+x2)%p:
            assert all(pow(diff,j,p)==int(j==0) for j in range(4))
# Enumerating one affine choice in each summand preserves the read.
for row in product(range(-1,3),repeat=6):
    options=[row[:2],row[2:4],row[4:]]
    assert min(map(max,options))==max(map(min,product(*options)))
# Both old minima and the requested power use the very same shift.
for x in (Q(i,30) for i in range(-90,91)):
    c = ((1+5*x,2),(4-x,5))
    m = [min(s) for s in c]
    h = (max(0,5*x-1),max(0,-1-x))
    H = sum(h)
    assert H==sum(d-v for d,v in zip((1+5*x,4-x),m))
    for i,d in enumerate((1+5*x,4-x)):
        for j in (0,1):
            assert min(d,c[i][j])+H>=m[i]+H==d+h[1-i]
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
# Check the endpoint Q=4, then larger Q, at maximal strength.
# Both cuts start from the same bound T, so M=2*T*Q^28 at both.
assert 2*(8*64+4)<=4**9 and 8*24*501<=4**9 and 8*4<=4**13
for q1 in (4,5,16,100,10**7):
    L=q1**14
    assert L**2==q1**28 and 1+q1**2+28*q1<=64*q1**2
    assert Q(8*(q1-1)*q1**2,L)<=Q(1,q1)
    assert Q(8*q1**2*64*q1**2+4,L)<=Q(1,2*q1)
    assert Q(24*q1**2*501*q1**2+4,L)<=Q(1,4*q1)
print("Integer alphabets, common modulus and half-perimeter bound OK")

from fractions import Fraction as Q
from itertools import product

def projection_check():
    # On an open interval in s between successive crossings and vertical
    # lines, any vertical slice has the same strict order of the lines.
    def intervals(xs):
        xs = sorted(set(xs))
        return ([xs[0]-1] + [(a+b)/2 for a,b in zip(xs,xs[1:])] + [xs[-1]+1]
                if xs else [Q(0)])
    def compare(planes, form):
        def at(s,r):
            return tuple(a*s+b*r+c for a,b,c in planes)
        vertical, lines = set(), set()
        for a,b,c in planes:
            for u,v,w in planes:
                if b!=v:
                    lines.add((Q(u-a,b-v), Q(w-c,b-v)))
                elif a!=u:
                    vertical.add(Q(w-c,a-u))
        cuts = vertical | {(d-b)/(a-c) for a,b in lines for c,d in lines if a!=c}
        clauses=set()
        for s in intervals(cuts):
            for r in intervals(a*s+b for a,b in lines):
                pieces=at(s,r)
                clauses.add(tuple(i for i,p in enumerate(pieces) if p<=form(pieces)))
        # Check rational test points, including points on cell boundaries.
        tested = ties = 0
        for s,r in product((Q(i,4) for i in range(-12,13)),repeat=2):
            pieces=at(s,r)
            represented=min(max(pieces[i] for i in clause) for clause in clauses)
            assert represented==form(pieces), (planes,s,r,pieces,represented)
            tested+=1
            ties+=len(set(pieces))<len(pieces)
        return len(clauses), tested, ties
    cases = [
        ([(0,0,2)], lambda x:x[0]),
        ([(0,0,0),(1,0,0),(0,0,1)], lambda x:max(x[0],min(x[1],x[2]))),
        ([(5,0,1),(0,0,2),(-1,0,4),(0,0,5)], lambda x:max(min(x[0],x[1]),min(x[2],x[3]))),
        ([(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,0),(1,1,1),(0,-1,2)],
         lambda x:min(max(x[:4]),max(x[4],min(x[5],x[6])))),
    ]
    for case in cases:
        c,t,n=compare(*case)
        print(f'{len(case[0])} planes, {c} distinct index sets, {t} checked points, {n} with ties')


projection_check()
