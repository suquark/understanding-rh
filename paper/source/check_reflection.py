"""Matrices and permutation multiplicities at fixed length.
Position numbers are zero-based except in the four-letter display."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product, permutations
from math import log,hypot,sqrt
from fractions import Fraction as F
from math import comb, factorial, prod


def shift_data(q, rows):
    """Flatten the d by d matrices in row-major order."""
    d = len(rows[0])
    squares = [tuple(x*y % q for x in row for y in row) for row in rows]
    C = squares[0]
    def add(A, B, sign=1):
        return tuple((x + sign*y) % q for x, y in zip(A, B))
    delta = [add(Q, C, -1) for Q in squares]
    H = {(0,)*(d*d)}
    for D in delta:
        H = {add(A, tuple(a*x for x in D)) for A in H for a in range(q)}
    H = sorted(H)
    ix = {A:i for i,A in enumerate(H)}
    sig = [[ix[add(D, A, -1)] for A in H] for D in delta]
    I = [tuple(int(i == j) for j in range(d)) for i in range(d)]
    left = [[I[x]+A[d*x:d*(x+1)] for x in range(d)] for A in H]
    # rows of R_B transpose, one row for each output y at the right
    right = [[add(C, B)[y::d]+I[y] for y in range(d)] for B in H]
    for i, s in enumerate(sig):
        assert sorted(s) == list(range(len(H)))
        for a, b in enumerate(s):
            assert s[b] == a
            got = tuple(sum(u*v for u,v in zip(x,y)) % q
                        for x in left[a] for y in right[b])
            assert got == squares[i]
    return H, sig, left, right


def pair(sig, lwords, rwords):
    index = defaultdict(list)
    for block, word in enumerate(rwords):
        for j, i in enumerate(word):
            index[block, i].append(block*len(word)+j)
    p = []
    for block, word in enumerate(lwords):
        seen = Counter()
        for i in word:
            p.append(index[sig[i][block], i][seen[i]])
            seen[i] += 1
    assert sorted(p) == list(range(len(p)))
    L, R = sum(lwords, ()), sum(rwords, ())
    assert all(L[n] == R[b] for n, b in enumerate(p))
    return tuple(p)


def direct(q, rows, left, right, h, lwords, rwords, p):
    """Apply both maps to each input basis term, independent of the block formula."""
    d = len(rows[0])
    N = len(p)
    inv = [p.index(i) for i in range(N)]
    got = Counter()
    for src in product(range(2*d), repeat=N):
        values = [[(x, row[src[n]]) for x,row in enumerate(left[n//h]) if row[src[n]]]
                  for n in range(N)]
        values += [[(y, row[src[inv[n]]]) for y,row in enumerate(right[n//h]) if row[src[inv[n]]]]
                   for n in range(N)]
        for entries in product(*values):
            a, c = zip(*entries)
            got[a] += prod(c)
    labels = sum(lwords+rwords, ())
    for out in product(range(d), repeat=2*N):
        assert got[out] % q == prod(rows[i][x] for i,x in zip(labels,out)) % q
    return d**(2*N)


def families(q, rows, full=False):
    H, sig, left, right = shift_data(q, rows)
    h, m = len(rows), len(H)
    classes = defaultdict(list)
    for word in product(range(h), repeat=h):
        classes[tuple(word.count(i) for i in range(h))].append(word)
    words_checked = coeffs = 0
    for tau, words in classes.items():
        assert len(words) == factorial(h)//prod(factorial(i) for i in tau)
        permutations = Counter()
        for choices in product(words, repeat=2*m):
            L, R = choices[:m], choices[m:]
            p = pair(sig,L,R)
            permutations[p] += 1
            if full:
                coeffs += direct(q,rows,left,right,h,L,R,p)
        assert sum(permutations.values()) == len(words)**(2*m)
        if len(set(rows)) == 1 and len(words)>1:
            assert len(permutations) < sum(permutations.values())
        words_checked += sum(permutations.values())
    assert sum(map(len,classes.values())) == h**h
    print(f"q={q} h={h} d={len(rows[0])} blocks={m} N={h*m}, "
          f"{words_checked} pairs of word lists, "
          + (f"{coeffs} output coefficients" if full else "block identities only"))


def type_counts():
    # Enumerate only the nonnegative solutions with the specified sum.
    def sizes(n, h):
        if h == 1:
            yield 1
        else:
            for k in range(n+1):
                for value in sizes(n-k, h-1):
                    yield comb(n,k)*value
    for h in range(1,9):
        ns = list(sizes(h,h))
        assert len(ns) == comb(2*h-1,h) < 4**h
        assert sum(ns) == h**h
    for D in range(2,9):
        for d in range(2,39):
            g = 0
            while D**g < 2*d:
                g += 1
            assert D**(g-1) < 2*d <= D**g
            if not (D & (D-1) or d & (d-1)):
                assert g == (d.bit_length()-1)//(D.bit_length()-1)+1
    # First integer strictly beyond the proof's cutoff. All units are bits.
    for a in range(1, 15):
        for sigma in (Fraction(1),Fraction(1,2),Fraction(3,7),Fraction(1,32)):
            s = (4*a+8)//sigma + 1
            assert (s-1)*sigma <= 4*a+8 < s*sigma
            g = s//a + 1
            assert s+1 <= a*g <= s+a
            assert 2*((1-sigma/4)*s-2) > (2-sigma)*a*g


if __name__ == "__main__":
    rows = [(1,0),(0,1)]
    H,sig,_,_ = shift_data(2,rows)
    assert H == [(0,0,0,0),(1,0,0,1)] and sig == [[0,1],[1,0]]
    L,R = ((0,1),(1,0)),((1,0),(0,1))
    p = tuple(j+1 for j in pair(sig,L,R))
    assert p == (2,4,1,3)
    print("Left lane to right lane", p)
    families(2,rows,True)
    families(2,[(0,0),(1,1)],True)
    families(3,[(1,2),(2,1)],True)
    families(3,[(1,1),(1,2)])
    families(5,[(2,1),(1,1)])
    families(2,[(1,0)]*3,True)
    families(2,[(1,0)],True)
    type_counts()
    print("Type counts through h=8, integer wire sizes and strict margins checked.")

for t in range(3,44):
    for h in [t,t+1,5*t]:
        d=F(h*(t-1),h-1)
        assert 0<d<=t
        assert -t+F(h-1,h)*d==-1
        g=(hypot(h*t-1,h-1)-hypot(h*t,h)+sqrt(2))/2
        assert g+1e-12 >= (sqrt(2)-(t+1)/hypot(1,t))/2
        assert abs(hypot(h*t+float(d),h)-hypot(h*t-1,h-1)-hypot(float(d)+1,1))<1e-10
q=n=2
words=list(product(range(q),repeat=n))
perms=list(permutations(range(n)))
size=total=0
for star,x,y,z in product(words,repeat=4):
    for a,b,c in product(perms,repeat=3):
        size+=1
        total+=sum(a==b==c==p and x==y==z==tuple(star[p[i]] for i in range(n)) for p in perms)
assert size==q**(4*n)*factorial(n)**3==2048 and total==q**n*factorial(n)==8
for n in range(1,33):
    assert abs(sum(log(i) for i in range(1,n+1))-log(factorial(n)))<1e-12
print('Triangles, projection, two-letter word tensor:',size,total)


for n, counts in enumerate([(4,2),(32,8),(384,48)],1):
    words=list(product(range(2),repeat=n))
    perms=list(permutations(range(n)))
    values=[int(x==tuple(y[i] for i in pi)) for pi in perms for y in words for x in words]
    assert (len(values),sum(values))==counts
    if n==2:
        assert [i%4 for i,x in enumerate(values) if x]==[0,1,2,3,0,2,1,3]
