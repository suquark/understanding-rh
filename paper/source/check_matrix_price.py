"""Exact checks for the words, projections and arithmetic in matrix-price.tex."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

source = ''.join(Path(__file__).with_name('matrix-price.tex').read_text().split())
for token in (
    r'\label{prop:matrix-price}', r'\label{eq:matrix-price}', r'\label{sec:matrix-price}',
    r'\Phi_{p,A}(\lambda)=d\log\!\left(\sum_{i=1}^np^{-\lambdae_i/d}\right)',
    r'P_{p,\lambda}(A)=-\lambda(\min_ie_i)\logp',
    r'G\le1+N\max_ie_i', r'\lambdae_i\logp',
    r'L_N-d\log2\leNP(A)\leL_N+(1+\ceil{\lgzG})d\log2',
    r'L_N\led\logZ=N\Phi_{p,A}(\lambda)\leL_N+d\logG',
    r'\big(1+\ceil{\lgz(1+N\max_ie_i)}\big)\|a-b\|_1<N\epsilon',
    r'\Phi_{p,A}'+"'" + r'(0+)=-\frac{\logp}{n}\sum_ie_i',
    r'=-\frac{\logp}{n}\,v_p(\detA)',
    r'\Phi_{2,V}(\lambda)=d\log(1+2^{-\lambda/d}+2^{-3\lambda/d})',
    r'\Phi_{3,V}(\lambda)=d\log(2+3^{-\lambda/d})',
    r'U=\diag(1,4,12)', r'\log(13/8)', r'\log(3/2)'
):
    assert token in source, token


def determinant(a):
    n = len(a)
    return sum((-1)**sum(u>v for j,v in enumerate(p) for u in p[:j]) *
               prod(a[i][k] for i,k in enumerate(p)) for p in permutations(range(n)))


def val(x,p):
    assert x
    t = 0
    while x%p == 0:
        x //= p
        t += 1
    return t


def rank(a,p):
    a = [[x%p for x in r] for r in a]
    i = 0
    for j in range(len(a)):
        k = next((k for k in range(i,len(a)) if a[k][j]),None)
        if k is None:
            continue
        a[i],a[k] = a[k],a[i]
        for k in range(i+1,len(a)):
            factor = a[k][j]*pow(a[i][j],-1,p)
            a[k] = [(x-factor*y)%p for x,y in zip(a[k],a[i])]
        i += 1
    return i


def diagonal(a):
    if not a:
        return ()
    a = [list(r) for r in a]
    pivot = next((i,j) for i,r in enumerate(a) for j,x in enumerate(r) if x)
    while True:
        i,j = pivot
        a[0],a[i] = a[i],a[0]
        for r in a:
            r[0],r[j] = r[j],r[0]
        if a[0][0]<0:
            a[0] = [-x for x in a[0]]
        s = a[0][0]
        for i in range(1,len(a)):
            q = a[i][0]//s
            a[i] = [x-q*y for x,y in zip(a[i],a[0])]
        for j in range(1,len(a)):
            q = a[0][j]//s
            for r in a:
                r[j] -= q*r[0]
        pivot = next(((i,j) for i,r in enumerate(a) for j,x in enumerate(r)
                      if (i==0)!=(j==0) and x), None)
        if pivot is None:
            bad = next(((i,j) for i,r in enumerate(a) for j,x in enumerate(r) if x%s),None)
            if bad is None:
                rest = diagonal([r[1:] for r in a[1:]])
                assert all(x%s==0 for x in rest)
                return (s,)+rest
            i,j = bad
            a[0] = [x+y for x,y in zip(a[0],a[i])]
            q = a[0][j]//s
            for r in a:
                r[j] -= q*r[0]
            pivot = 0,j
        assert 0 < a[pivot[0]][pivot[1]] < s


V = [[1,y,y*y] for y in (5,7,11)]
U = [[1,0,0],[0,4,0],[0,0,12]]
assert determinant(V)==determinant(U)==48
assert diagonal(V)==(1,2,24)
assert diagonal(U)==(1,4,12)
assert [rank(V,p) for p in (2,3,5)]==[rank(U,p) for p in (2,3,5)]==[1,2,3]
assert sum(Q(1,2**val(x,2)) for x in diagonal(V))==Q(13,8)
assert sum(Q(1,2**val(x,2)) for x in diagonal(U))==Q(3,2)
assert [Q(val(determinant(V),p),3) for p in (2,3)]==[Q(4,3),Q(1,3)]

count = 0
for n,r in ((2,range(-3,4)),(3,range(-1,2))):
    for flat in product(r,repeat=n*n):
        a = [flat[i:i+n] for i in range(0,n*n,n)]
        det = determinant(a)
        if not det:
            continue
        s = diagonal(a)
        assert prod(s)==abs(det)
        for p in (2,3,5):
            exps = [val(x,p) for x in s]
            assert exps.count(0)==rank(a,p)
            assert sum(exps)==val(det,p)
            assert min(exps)==min(val(x,p) for x in flat if x)
        count += 1
print('Nonsingular matrices, determinant, rank and minimum valuation:',count)

count = 0
for exps,p,N,q in product(((0,), (4,), (0,1,3), (0,0,1), (0,2,2), (1,2,3), (0,3,3,5)),
                           (2,3), (1,2,3,5,8), (1,2,3)):
    counts = Counter(map(sum,product(exps,repeat=N)))
    if exps==(0,1,3) and N==2:
        assert counts[3]==2
    G = len(counts)
    assert 1 <= G <= N*max(exps)+1
    price = lambda t,m: Q(m,p**(q*t))
    Z = sum(price(t,m) for t,m in counts.items())
    assert Z == sum(price(t,1) for t in exps)**N
    best = max(price(t,m) for t,m in counts.items())
    bit = max(price(t,2**(m.bit_length()-1)) for t,m in counts.items())
    rounds = (G-1).bit_length()
    assert best/2 <= bit <= best <= Z <= G*best
    assert bit <= Z <= bit*2**(1+rounds)
    count += 1
print('Exact grouped sums and binary projection bounds:',count)
print('V and U at 2, scale and distance one: log(13/8), log(3/2)')
