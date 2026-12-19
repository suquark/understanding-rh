"""Contracting wires, count vectors and common direct sums."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

import collections, itertools, math
from itertools import product
from math import comb
from fractions import Fraction as F

for n in range(1,6):
    counts=collections.Counter()
    for state in itertools.product(range(3),repeat=n+1):
        if all(v==state[0] for v in state):counts[state[0],state[-1]]+=1
    assert counts=={(0,0):1,(1,1):1,(2,2):1}
print('Identity chain lengths 1–5 contracted exactly')
for n in range(1,7):
    for m in range(1,5):
        orig=collections.Counter(tuple(w.count(i) for i in range(m)) for w in itertools.product(range(m),repeat=n))
        assert len(orig)<=(n+1)**m
        assert all(M==math.factorial(n)//math.prod(math.factorial(i) for i in a) for a,M in orig.items())
print('Multinomial multiplicities and group counts verified for m ≤ 4, n ≤ 6')

# Four copies of the same diagonal matrix at 2, grouped by the number of 2s.
c2=F(3,2)
terms = [F(comb(4,i), 2**i) for i in range(5)]
assert terms == [1,2,F(3,2),F(1,2),F(1,16)]
assert max(terms) == 2 <= sum(terms) == c2**4 <= len(terms)*max(terms) == 10

# A residue class is shared at 3 but not at 2.
A,B = (1,1,1,1),(1,1,1,4)
def key(p,X):
    return (p,tuple(u%p for u in X))
assert key(3,A)==key(3,B) and key(2,A)!=key(2,B)

from itertools import permutations
def orbit(a):
    return {tuple(a[2*i+j] for i in r for j in c)
            for r in permutations(range(2)) for c in permutations(range(2))}
a,b = (1,1,0,0),(1,0,0,1)
assert sorted(a)==sorted(b) and orbit(a).isdisjoint(orbit(b))
assert orbit(key(3,A)[1])==orbit(key(3,B)[1])
assert orbit(key(2,A)[1]).isdisjoint(orbit(key(2,B)[1]))
print("Renumbering at two sites OK")

assert all((1-4**r)%3==0 for r in range(1,40))

# Translated targets are indexed by the whole box, even if different
# indices translate the site list by exactly the same vector.
for m in (2,3,4):
    R = m*m
    for edges in [(), ((0,1),), ((0,1),(1,2)), ((0,1),(1,2),(3,1))]:
        n = len(edges)
        G = list(product(range(R),repeat=n))
        M0 = len(G)
        assert M0 == R**n
        z = {i:sum(j*(b-a) for j,(a,b) in zip(i,edges)) for i in G}
        if n >= 2:
            assert len(set(z.values())) < M0
        lines = 0
        for e,(a,b) in enumerate(edges):
            groups = collections.defaultdict(list)
            for i in G:
                groups[i[:e]+i[e+1:]].append(i)
            assert len(groups)*R == M0
            for members in groups.values():
                assert [i[e] for i in members] == list(range(R))
                assert all(z[i]+b == z[j]+a for i,j in zip(members,members[1:]))
                assert z[members[-1]]+b-z[members[0]]-a == R*(b-a)
                lines += 1
        # Units of log(3) for the norm contribution of all the long wires.
        assert F(m*lines,2*M0) == F(n,2*m)
print("Translated wire counts, repeated positions and long-wire endpoints agree.")
