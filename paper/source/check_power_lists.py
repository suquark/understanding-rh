"""Small independent checks for the wire and degree calculations."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from collections import Counter
from fractions import Fraction as R
from functools import cache
from itertools import product
from math import comb, prod


def add(u, v):
    return tuple(a+b for a,b in zip(u,v))


def sub(u, v):
    return tuple(a-b for a,b in zip(u,v))


def dot(u, v):
    return sum(a*b for a,b in zip(u,v))


def clean(table):
    return {t:c for t,c in table.items() if c}


def box(a):
    return product(*(range(x+1) for x in a))


def multi(a,b):
    return prod(comb(x,y) for x,y in zip(a,b))


forms = ((1,0),(0,1),(1,2),(-2,1))
row = (2,-1)
col = (2,-1,-3,-4)
delta = 3
row1 = tuple(x-delta for x in row)
col1 = tuple(x-delta for x in col)
col2 = tuple(x-2*delta for x in col)


@cache
def poly(n):
    """Direct integer expansion in two variables."""
    table = {(0,0):1}
    for r,(a,b) in zip(n,forms):
        for _ in range(r):
            out = Counter()
            for (x,y),c in table.items():
                out[x+1,y] += c*a
                out[x,y+1] += c*b
            table = clean(out)
    return table


def direct(n,p,q):
    """Expand u^n(X)u^p(Y)u^q(X+Y) without any duplicate powers."""
    table = Counter()
    for d,a in poly(n).items():
        for e,b in poly(p).items():
            for j,c in poly(q).items():
                for k in box(j):
                    table[add(d,k),add(e,sub(j,k))] += a*b*c*multi(j,k)
    return clean(table)


def maps(n,p,q,drop_duplicate=False,drop_sign=False):
    """Compute the two local matrices and compare the degree scores termwise."""
    table = Counter()
    for i in box(p):
        other = sub(p,i)
        factor = multi(p,i)*(-1 if sum(i)%2 and not drop_sign else 1)
        for d0,x in poly(add(n,i)).items():
            for D,y in poly(add(other,q)).items():
                for k in box(D):
                    if drop_duplicate and sum(k):
                        continue
                    d,e = add(d0,k), sub(D,k)
                    score1 = dot(col,n) + dot(col1,i) + dot(row1,k) - dot(row,d)
                    score2 = dot(col1,other) + dot(col2,q) - dot(row1,D)
                    score = dot(col,n) + dot(col1,p) + dot(col2,q) - dot(row,d) - dot(row1,e)
                    assert score1+score2 == score
                    table[d,e] += factor*x*y*multi(D,k)
    return clean(table)


def wire():
    zero = (0,)*len(forms)
    unit = (1,0,0,0)
    assert maps(zero,zero,unit,drop_duplicate=True) != direct(zero,zero,unit)
    assert any(sum(e)<1 for d,e in maps(zero,unit,zero,drop_sign=True))
    choices = [a for a in box((2,)*len(forms)) if sum(a)<=2]
    for n,p in product(choices,repeat=2):
        combined = Counter()
        for d,c in poly(n).items():
            for e,r in poly(p).items():
                old = dot(col,n)-dot(row,d)
                shifted = dot(col1,p)-dot(row1,e)
                wire_score = -delta*sum(e)
                assert old+shifted+wire_score == dot(col,n)+dot(col1,p)-dot(row,add(d,e))
                combined[add(d,e)] += c*r
        assert clean(combined) == poly(add(n,p))
        for q in choices:
            table = maps(n,p,q)
            assert table == direct(n,p,q)
            assert all(sum(e)>=sum(p) for d,e in table)
            cut = {(d,e):c for (d,e),c in table.items() if sum(e)==sum(p)}
            goal = {(d,e):x*y for d,x in poly(add(n,q)).items() for e,y in poly(p).items()}
            assert cut == goal
    print(f'{len(choices)**2} convolutions and {len(choices)**3} three-layer arrays passed.')



wire()

# Prefix weights in the paper. Check the two stopping conditions
# by summing the full words, including every possible suffix.
for N,K in product(range(1,6),range(7)):
    for z in (R(K,N+K), R(K,2*(N+K)), R(K,3*(N+K))):
        w = [comb(N+k-1,k)*z**k*(1-z)**N for k in range(K+1)]
        u = [comb(K+j,j)*z**(K+1)*(1-z)**j for j in range(N)]
        x,y = Counter(),Counter()
        for word in product((0,1),repeat=N+K):
            d = sum(word)
            weight = z**d*(1-z)**(N+K-d)
            i = j = 0
            for bit in word:
                i += bit
                j += 1-bit
                if j == N:
                    x[i] += weight
                    break
                if i == K+1:
                    y[j] += weight
                    break
        assert w == [x[i] for i in range(K+1)]
        assert u == [y[j] for j in range(N)]
        assert sum(w)+sum(u)==1 and sum(u)<=N*u[-1]<=K*w[-1]
        assert max(w)*(2*K+1)>=1
print("Finite prefix counts and the common wire cutoff passed.")

# Check the actual finite list and the first passing dyadic length.
# The upper endpoint is a uniform bound even when a is irrational.
from math import ceil, expm1, log
cases=0
for B,a0,eps in product((R(0),R(1,4),R(1),R(3)),(R(1,4),R(1),R(11,3)),(R(1,2),R(2),R(8))):
    s = (2*ceil(B/a0)+1+ceil(6*B/eps)).bit_length()
    def passes(N):
        return 2*B*(2*ceil(N*B/a0)+1).bit_length()<N*eps
    assert passes(2**(2*s))
    j = next(i for i in range(2*s+1) if passes(2**i))
    assert not any(passes(2**i) for i in range(j))
    N=2**j
    K=ceil(N*B/a0)
    assert K*a0>=N*B and K<=N*ceil(B/a0)
    for a in (a0, a0+R(1,7)):
        words = [log(comb(N+k-1,k)) for k in range(K+1)]
        for d in (0, B/100, B/3, B):
            best=max((d*w-float(a)*k)/N for k,w in enumerate(words))
            limit = 0 if d==0 else -d*log(-expm1(-a/d))
            gap = B*log(2*K+1)/N
            assert -1e-12 <= limit-best <= gap+1e-12 and gap < eps/2
            cases+=1
print(cases, "uniform comparisons for the first passing finite list.")

# Counterchecks. Outside the prescribed truncation the tail need not
# be bounded by K times the last term. Equality in the search test fails.
assert (1-R(9,10))*(2*1+1)<1 and 1*R(9,10)>1*(1-R(9,10))
assert 2*1*(2*4+1).bit_length()==4*2
assert not 2*1*(2*4+1).bit_length()<4*2
assert 2*1*(2*8+1).bit_length()<8*2

# The first one-sided bound controls the minimum on each fixed
# strip. The map may cycle, so no induction on the distance to
# a vertex is available. Test arbitrary signed arrays with zero ends.
checks=cycles=0
for q in range(1,17):
    def step(j):
        return 2*j if j<=q-j else 2*j-q
    for example in (lambda j:j*(q-j), lambda j:(-1)**j*j*(q-j)*(q-2*j),
                    lambda j:-int(0<j<q), lambda j:int(0<j<q)):
        E=list(map(example,range(q+1)))
        assert E[0]==E[q]==0
        error=max(E[step(j)]-2*E[j] for j in range(q+1))
        m=min(E)
        assert m<=2*m+error and m>=-error
        if q>=3 and q%2 and E==[-int(0<j<q) for j in range(q+1)]:
            assert m==-error==-1
            cycles+=1
        checks+=1
assert cycles
print(checks,"minimum bounds checked, including",cycles,"sharp examples on cycles.")
