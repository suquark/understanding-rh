"""The integer comparison and changes of the prime set at cell boundaries."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from math import prod
from itertools import product

q = 1000003
assert (1000**2 < q < 1001**2 and all(q%d for d in range(2,1001)))

def cost(ps):
    D=prod(p*p for p in ps)
    return prod(p**((p-1)*(D//(p*p))) for p in ps), D
assert cost([])==(1,1)
a,b=cost([2,3])
x,y=cost([2])
assert (a,b,x,y)==(3359232,36,2,4)
assert x**b<a**y

for subset in product((0,1),repeat=4):
    primes=(2,3,5,7)
    B=prod(p*p for p in primes)
    S=[p for p,t in zip(primes,subset) if t]
    D=prod(p*p for p in S)
    assert B%D==0
    for p in S:assert (p-1)*(D//(p*p))*(B//D)==(p-1)*(B//(p*p))
print("The same prime count at the individual and common periods verified.")

for b in range(2,31):
    for m in range(b+1,100):
        assert F(b,m)<F(2*b+1,2*m+1)<F(2*b+1,2*m)<F(2*b,m)-F(1,2*m)
for S, z in [((2,3),3359232),((2,),512)]:
    assert z==prod(p for j in range(1,37) for p in S if j%p==0 and j%(p*p))
    assert z==prod(p**((p-1)*(36//(p*p))) for p in S)

# The endpoint b=m is permitted by the integer comparison.
for b in range(1,15):
    for m in range(b,20):
        lower = F(2*b+1,2*m+1)
        upper = F(2*b+1,2*m)
        assert F(b,m) <= lower < upper == F(b,m)+F(1,2*m)
        assert (lower == F(b,m)) == (b == m)
# At a common period, equality and the first minimizing index are preserved.
samples = [(2,3),(2,),(3,),(2,),()]
for length in range(1,len(samples)+1):
    batch = samples[:length]
    period = prod(p*p for p in set().union(*batch))
    scores = [cost(S) for S in batch]
    integers = [u**(period//d) for u,d in scores]
    assert all((u**e <= v**d) == (integers[i]<=integers[j])
               for i,(u,d) in enumerate(scores) for j,(v,e) in enumerate(scores))
    k = min(range(length),key=integers.__getitem__)
    assert all(integers[j] > integers[k] for j in range(k))
    for b,m,q0 in [(1,1,2),(1,4,2),(2,7,3)]:
        passes = [u*(2*m)**((2*b+1)*d) <= q0**d*(2*m+1)**((2*b+1)*d) for u,d in scores]
        assert passes[k] == any(passes)

# A missing fraction of a cell is assigned to the zero choice.
# Average over all choices, then compare with the product of the affine factors.
assert max(map(min,[(2,0),(0,2)])) == 0
assert tuple((a+b)//2 for a,b in zip((2,0),(0,2))) == (1,1)
for cells in range(1,5):
    for theta in (F(1,9),F(2),F(17,5)):
        M = 2
        P = lambda x: 1+(theta*M)**2-theta*x
        weights = [(F(i+1,i+3), F(1,i+3), F(1,i+3)) for i in range(cells)]
        for s in range(5):
            data = [((s+i)%3,(2*s+i+1)%3,0) for i in range(cells)]
            mixed = [sum(w*g for w,g in zip(row,v)) for row,v in zip(weights,data)]
            avg = sum(prod(weights[i][j]*P(data[i][j]) for i,j in enumerate(js))
                      for js in product(range(3),repeat=cells))
            assert avg == prod(map(P,mixed)) > 0
for J in (100000,120000):
    # Keep the exponents of b symbolic. The scales themselves are enormous.
    X = 2*J+100
    C = X+4
    M = 3-X
    theta_over_two = 1+J
    assert C+2*(theta_over_two+M) == -88
    assert F(1,2)-F(51,2*J+100) == F(J-1,X)
    assert C-4*J == 104-2*J < 0
print("Integer ties and the affine mixture identity verified.")
