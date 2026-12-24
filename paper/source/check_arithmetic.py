"""The integer comparison and changes of the prime set at cell boundaries."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from math import prod
from itertools import product

q = 2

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

for S, z in [((2,3),3359232),((2,),512)]:
    assert z==prod(p for j in range(1,37) for p in S if j%p==0 and j%(p*p))
    assert z==prod(p**((p-1)*(36//(p*p))) for p in S)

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
    # At this common period raising both sides to period/D preserves ties.
    for m,base in [(1,1),(1,2),(2,2),(7,3)]:
        bound=base**m*m**32
        passes=[u**m<=bound**d for u,d in scores]
        assert passes==[z**m<=bound**period for z in integers]
        assert passes[k]==any(passes)

# Opening example. The second of two cells moves by one negative period.
z=[F(1),F(3,2),F(2)]
cells=[(z[i]*F(q)**e,z[i+1]*F(q)**e) for i,e in enumerate((0,-1))]
assert cells==[(1,F(3,2)),(F(3,4),1)] and prod(r/l for l,r in cells)==2
assert [sum(l<x<=r for l,r in cells) for x in (F(3,4),1,F(4,3),F(3,2))]==[0,1,1,1]
# Choose A with one extra place because the final interval can be incomplete.
for epsilon in (F(1,7), F(5,23), F(1,3), F(48,101)):
    for cap in (1,33,1000):
        A=1+(-(-cap//epsilon))
        assert (A-1)*epsilon>=cap and 1+epsilon<q

# Rational enclosures for checking the rounding and horizontal tick positions.
def reduced_log(x):
    z=(x-1)/(x+1)
    assert F(0)<=z<=F(1,3)
    lo=2*sum(z**(2*i+1)/(2*i+1) for i in range(20))
    return lo,lo+2*z**41/(41*(1-z*z))

def log_interval(x):
    x=F(x)
    k=0
    while x>2:
        x/=2
        k+=1
    return tuple(a+k*b for a,b in zip(reduced_log(x),reduced_log(F(2))))

from pathlib import Path
import re
text=(Path(__file__).resolve().parent/'opening.tex').read_text(encoding='utf-8')
fig=text.split(r'\art{fig:prime-slide}',1)[1].split(r'\stoppic',1)[0]
raw=re.search(r'\\foreach\s+\\l/\\r/\\y/\\p/\\g\s+in\s*\{(.*?)\}\s*\{',fig,re.S).group(1)
rows=re.findall(r'([\d.]+)/([\d.]+)/([\d.]+)/\{([\d,]+)\}/([\d.]+)',raw)
assert len(rows)==4
primes=[p for p in range(2,19) if all(p%j for j in range(2,p))]
def prime_set(s):
    return tuple(p for p in primes if 9<s*p<=18)

cuts=sorted({F(1),F(3,2)}|{F(a,p) for p in primes for a in (9,18) if 1<F(a,p)<F(3,2)})
assert cuts==[1,F(18,17),F(9,7),F(18,13),F(3,2)]
span=log_interval(F(3,2))
failed=[]
for i,(l,r,y,ps,g) in enumerate(rows):
    first,last=cuts[i:i+2]
    selected=prime_set((first+last)/2)
    assert selected==tuple(map(int,ps.split(',')))==prime_set(last)
    assert (prime_set(first)==selected)==(i==0)
    for point,pos in ((first,F(l)),(last,F(r))):
        lo,hi=log_interval(point)
        assert pos-F(1,200)<370*lo/span[1]<=370*hi/span[0]<pos+F(1,200)
    low,high=[sum(F(p-1,p*p)*log_interval(p)[side] for p in selected) for side in (0,1)]
    assert F(g)-F(1,2000)<low<=high<F(g)+F(1,2000)
    # Actual integer comparison in the example, including the largest D=5,909,761.
    U,D=cost(selected)
    passes=5**D*U <= 8**D
    assert passes==(high<log_interval(F(8,5))[0])==(F(y)<F('25.3'))
    if not passes:
        assert low>log_interval(F(8,5))[1]
        failed.append((first,last))
assert failed==[(1,F(18,17)),(F(9,7),F(18,13))]
assert prod(r/l for l,r in failed)==F(252,221)
print('Half-open intervals, scores, plotted prime sets and failed length log(252/221) verified.')

for J in (100000,120000):
    # Exponents of b in the actual scale, with q<=b.
    X=2*J+100
    C,U,M=X+4,X+2,3-X
    assert 2*(J+1)+C+2*M==-88
    assert U+M+1-C==2-X and 2-X+1<=-J
    assert C-32*J+1<=-3*J and C+U-32*J<0
    assert F(1,2)-F(51,2*J+100)==F(J-1,X)
print('Integer threshold, ties and simultaneous rounding error exponents verified.')

# Check the same shifts at every representative of the dilation interval.
from check_choice import sample, two_mark_example
two_mark_example()
sample(1,5,32,F(1))
sample(1,12,64,F(1,4))
sample(2,2,48,F(1,2))
