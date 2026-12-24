"""Exact checks for the shared permutation, the row price and two commutators.

All indices start at zero. The computation uses small arrays and symbolic
size bounds. It does not enumerate the matrices at the final input sizes.
"""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import ceil, comb, factorial, prod


def sizes():
    for q,k in ((2,1),(2,2),(2,3),(3,1),(3,2),(5,1)):
        d = q**k
        a,h,u = k+1,q**d,q**(d*(d+1)//2)
        n = u*h
        assert q**(a-1) < 2*d <= q**a
        assert n//u == h and n == q**(d*(d+3)//2)
        types = comb(2*h-1,h-1)
        assert (types-1).bit_length() <= 2*h
        assert F(2*u*h,2*n) == 1 and F(a,2*u*h) == F(a,2*n)
        if (q,k) == (2,1):
            assert (a,d,h,u,n,types) == (2,2,4,8,32,35)
            words = product(range(h),repeat=h)
            assert len({tuple(w.count(i) for i in range(h)) for w in words}) == types
        if (q,k) == (3,1):
            assert (a,d,h,u,n) == (2,3,27,729,19683)
    print("Block lengths, type counts and the factor a/(2n) checked.")


def permute(p,word):
    out = [None]*len(p)
    for i,j in enumerate(p):
        out[j] = word[i]
    return tuple(out)


def list_transfer(q,n,a):
    # The same listed permutation acts on every coordinate. Each input
    # copy has its own permutation rho and its own word.
    group = tuple(permutations(range(n)))
    labels = (group[0],group[-1],group[-1])
    if n == 3:
        labels += ((1,2,0),)
    words = tuple(product(range(q),repeat=n))
    bundles = tuple(product(words,repeat=a))
    central = Counter()
    count = 0
    for label,p in enumerate(labels):
        seen = set()
        for rho in product(group,repeat=a):
            sigma = tuple(permute(p,r) for r in rho)
            assert sigma not in seen
            seen.add(sigma)
            recovered = tuple(tuple(s[j] for j in p) for s in sigma)
            assert recovered == rho
            for bundle in bundles:
                original = tuple(permute(r,w) for r,w in zip(rho,bundle))
                second = tuple(tuple(w[j] for j in s) for w,s in zip(original,sigma))
                assert tuple(zip(*second)) == permute(p,tuple(zip(*bundle)))
                if rho == (group[0],)*a:
                    central[label,bundle,second] += 1
                count += 1
        assert len(seen) == factorial(n)**a
    assert central == Counter((i,b,tuple(permute(p,w) for w in b))
                              for i,p in enumerate(labels) for b in bundles)
    assert count == len(labels)*factorial(n)**a*q**(a*n)
    return count


def matching(q,d,a):
    # Matrix entries are listed row by row. Keep q^a columns including
    # the zero padding. The two occurrences of a repeated row must match
    # by occurrence number, even when the words are in different orders.
    rows = tuple(product(range(q),repeat=d))
    h = len(rows)
    mats = [tuple(t[max(i,j)*(max(i,j)+1)//2+min(i,j)]
                  for i,j in product(range(d),repeat=2))
            for t in product(range(q),repeat=d*(d+1)//2)]
    index = {m:i for i,m in enumerate(mats)}
    assert len(index) == q**(d*(d+1)//2) and q**a >= 2*d
    eye = [tuple(int(i==j) for j in range(d)) for i in range(d)]
    pad = (0,)*(q**a-2*d)
    partners = {}
    for i,v in enumerate(rows):
        square = tuple(x*y%q for x in v for y in v)
        for j,m in enumerate(mats):
            other = tuple((x-y)%q for x,y in zip(square,m))
            partners[i,j] = index[other]
            left = [eye[b]+m[b*d:(b+1)*d]+pad for b in range(d)]
            right = [other[b*d:(b+1)*d]+eye[b]+pad for b in range(d)]
            assert tuple(sum(x*y for x,y in zip(l,r))%q for l in left for r in right) == square
    assert all(partners[i,b] == j for (i,j),b in partners.items())
    base = (1,)+tuple(range(1,h))             # no zero vector in the test type
    def rotate(w,k):
        k %= h
        return w[k:]+w[:k]
    left = [rotate(base,i) for i in range(len(mats))]
    right = [rotate(base[::-1],2*i+1) for i in range(len(mats))]
    target = []
    for j,word in enumerate(left):
        occurrences = Counter()
        for i in word:
            b = partners[i,j]
            hits = [k for k,x in enumerate(right[b]) if x == i]
            k = hits[occurrences[i]]
            target.append(h*b+k)
            occurrences[i] += 1
    assert sorted(target) == list(range(h*len(mats)))
    return len(target)


# Independent regression for the earlier two-commutator argument.
def commutator(q,d):
    vectors = tuple(product(range(q),repeat=d))
    def shift(x,i,sign=1):
        return x[:i]+((x[i]+sign)%q,)+x[i+1:]
    def matrix(entry):
        return tuple(tuple(entry(y,x)%q for x in vectors) for y in vectors)
    def transpose(m):
        return tuple(zip(*m))
    def multiply(m,n):
        cols = transpose(n)
        return tuple(tuple(sum(a*b for a,b in zip(row,col))%q for col in cols) for row in m)
    def subtract(m,n):
        return tuple(tuple((a-b)%q for a,b in zip(r,s)) for r,s in zip(m,n))
    def act_B(m,n):
        return multiply(m,transpose(n))
    unit = matrix(lambda y,x: int(y==x))
    zero = matrix(lambda y,x: 0)
    R = matrix(lambda y,x: sum(y==shift(x,i) for i in range(d)))
    assert (R == transpose(R)) == (q == 2)
    for i in range(d):
        # The slice of X at Q index i is the diagonal N_i.
        N = matrix(lambda y,x: x[i] if y==x else 0)
        C = subtract(act_B(N,transpose(R)),multiply(R,N))
        assert C == matrix(lambda y,x: int(y==shift(x,i)))
        if q == 3:
            assert subtract(act_B(N,R),multiply(R,N)) != C
        for j in range(d):
            D = matrix(lambda y,x: x[j] if y==shift(x,j,-1) else 0)
            wire = subtract(multiply(D,C),act_B(C,transpose(D)))
            assert wire == (unit if i == j else zero)
            if i == j:
                assert subtract(multiply(D,C),act_B(C,D)) != unit
    if (q,d) == (2,2):
        assert vectors == ((0,0),(0,1),(1,0),(1,1))
        assert R == ((0,1,1,0),(1,0,0,1),(1,0,0,1),(0,1,1,0))
        assert shift((1,0),0) == (0,0)
    if (q,d) == (3,2):
        x = (2,1)
        assert shift(x,0) == (0,1)
        assert (shift(x,0)[0]-x[0])%q == 1    # 0-2=1 in F_3
        assert shift(x,0)[1] == x[1] == 1    # the two terms cancel
        assert shift(shift(x,0),1,-1) == (0,0)
    return len(vectors)**2*d*d


def direct_restriction(q,d):
    # All products here are computed in the prime field.
    vectors=list(product(range(q),repeat=d))
    h=q**d
    def shift(x,j):return x[:j]+((x[j]+1)%q,)+x[j+1:]
    def f(x,a):return prod(xi-k for xi,ai in zip(x,a) for k in range(ai))%q
    # V has columns the product functions. Invert it by row operations.
    V=[[f(x,a) for a in vectors] for x in vectors]
    M=[[v for v in row]+[int(i==j) for j in range(h)] for i,row in enumerate(V)]
    for i in range(h):
        assert M[i][i] and all(not M[i][j] for j in range(i+1,h))
        M[i]=[(v*pow(M[i][i],-1,q))%q for v in M[i]]
        for j in range(i+1,h):
            M[j]=[(v-M[j][i]*w)%q for v,w in zip(M[j],M[i])]
    even=[i for i,a in enumerate(vectors) if sum(a)%2==0]
    r=len(even)
    assert 2*r-h==sum((-1)**a for a in range(q))**d>=0
    E=[[row[i] for i in even] for row in V]
    F=[M[i][h:] for i in even]
    Ix={x:i for i,x in enumerate(vectors)}
    eye=[[int(a==b) for b in range(r)] for a in range(r)]
    def contract(l,r,weights):
        return [[sum(a*w*b for a,w,b in zip(row,weights,col))%q for col in zip(*r)] for row in l]
    def minus(A,B):return [[(a-b)%q for a,b in zip(l,r)] for l,r in zip(A,B)]
    assert contract(F,E,[1]*h)==eye
    spoiled=0
    for j in range(d):
        # tau f(x) = f(x+u_j). F tau permutes columns, tau E permutes rows.
        idx=[Ix[shift(x,j)] for x in vectors]
        Ft=[[row[idx.index(k)] for k in range(h)] for row in F]
        tE=[E[k] for k in idx]
        assert contract(Ft,E,[1]*h)==contract(F,tE,[1]*h)==eye
        for i in range(d):
            diag=[x[i] for x in vectors]
            out=minus(contract(Ft,E,diag),contract(F,tE,diag))
            assert out==(eye if i==j else [[0]*r for _ in range(r)])
            if i==j and q>2:
                wrong=[E[idx.index(k)] for k in range(h)]
                spoiled+=minus(contract(Ft,E,diag),contract(F,wrong,diag))!=eye
    if q>2: assert spoiled>0
    return r*r*d*d


def one_family(q,d):
    vectors=list(product(range(q),repeat=d))
    rows=[v for v in vectors if sum(v)%q==1]
    s=len(rows)
    assert s==q**(d-1)
    def add(x,y):return tuple((u+v)%q for u,v in zip(x,y))
    def sub(x,y):return tuple((u-v)%q for u,v in zip(x,y))
    def act(x,g):return tuple((u+sum(x)*v)%q for u,v in zip(x,g))
    # Verify the site map, including singular choices and targets containing zero.
    for g,x,y in product(vectors,repeat=3):
        assert act(add(x,y),g)==add(act(x,g),act(y,g))
    assert all(act(x,g)==add(x,g) for x,g in product(rows,vectors))
    assert any(act(x,g)!=add(x,g) for x,g in product(vectors,vectors))
    count=0
    if s<=4:
        for x in product(vectors,repeat=s):
            images=set()
            for y in permutations(rows):
                g=tuple(map(sub,x,y))
                assert tuple(map(act,y,g))==x
                assert tuple(map(sub,x,g))==y
                images.add(g)
            assert len(images)==factorial(s)
            count+=len(images)
    else:
        for target in vectors:
            x=(target,)*s
            images=set()
            for i in range(s):
                y=rows[i:]+rows[:i]
                g=tuple(map(sub,x,y))
                assert tuple(map(act,y,g))==x
                assert tuple(map(sub,x,g))==tuple(y)
                images.add(g)
            assert len(images)==s
            count+=len(images)
    return count


def price(T):
    assert T>=3
    H=T*T
    Y=9*T**5
    lam=6*H
    diff=F(1,2*T)
    assert lam**2==8*Y*diff
    assert Y**2+(lam//2)**2 <= (Y+diff)**2
    for k,logq in product(((2*T)**6,(2*T)**6+1,2*(2*T)**6),(1,F(3,2),2)):
        assert 4*H+2*lam+Y < 16*T**5 <= F(k,4*T)
        # The price of a single signed sum on P,A,B and the possible lost row bit.
        row = (k+1)*(H-F(3,4*T))*logq + 3*H*logq
        supplied = row + (Y+diff)*k*logq + Y + lam
        wanted = (Y+H)*k*logq - lam
        assert wanted-supplied == (F(k,4*T)-4*H+F(3,4*T))*logq-2*lam-Y > 0
    assert 2*H-F(3,2*T)-(H-1)-H==1-F(3,2*T)
    return (2*T)**6


sizes()
print("Even-index restriction", [direct_restriction(*p) for p in [(2,1),(2,2),(2,3),(3,2),(3,3),(5,2)]])
print("Independent shifts", [one_family(*p) for p in [(2,2),(2,3),(3,2),(3,3),(5,2)]])
print("Simultaneous list entries",
      sum(list_transfer(*args) for args in ((2,2,3),(2,3,2),(3,2,2))))
print("Matched positions in two-coordinate examples",
      [matching(2,2,2),matching(3,2,2)])
# d=2 illustrates the matrix identities over both fields. For q=3
# the first size from d=q^k is d=3, tested separately above.
print("Entries of the two independent wires",
      [commutator(2,2),commutator(3,2),commutator(3,3)])
for T in (3,4,10,80,16**3000,17**3000):
    price(T)
print("One scale, one binary sum and the strict price inequality checked.")
