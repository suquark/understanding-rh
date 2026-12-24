"""Read the sample matrices and independently check interpolation, collisions and digit lifts."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, prod
import re

from paper_test import pieces


def compact(name):
    # Ignore TeX spacing commands while preserving the matrix row breaks.
    return ''.join(re.sub(r'(?<!\\)\\(?:\s|[,;!])','',pieces[name]).split())


guide = compact('guide')
local = compact('local')
digits = compact('k8extraction')


def equation(text, label):
    marker = r'\label{' + label + '}'
    assert text.count(marker) == 1, label
    return text.split(marker)[1].split(r'\end{equation}', 1)[0]


def matrix(text, marker):
    """Read integer and rational entries. Discard only the delimiters."""
    begin = marker + r'\begin{pmatrix}'
    assert text.count(begin) == 1, marker
    raw = text.split(begin)[1].split(r'\end{pmatrix}', 1)[0]
    raw = re.sub(r'\\(?:t?frac)\{(-?\d+)\}\{(\d+)\}', r'\1/\2', raw)
    rows = tuple(tuple(Q(x) for x in row.split('&')) for row in raw.split(r'\\'))
    assert len(rows) == 3 and all(len(row) == 3 for row in rows)
    return rows


def mm(a, b):
    assert all(len(row) == len(b) for row in a)
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def mod(a, p):
    assert all(Q(x).denominator == 1 for row in a for x in row)
    return tuple(tuple(int(x) % p for x in row) for row in a)


def det(a):
    """Fraction-free elimination. The independent product formula uses the sample points."""
    assert a and all(len(row) == len(a) for row in a)
    assert all(Q(x).denominator == 1 for row in a for x in row)
    a = [list(map(int, row)) for row in a]
    prev = sign = 1
    for k in range(len(a)-1):
        if not a[k][k]:
            row = next((i for i in range(k+1, len(a)) if a[i][k]), None)
            if row is None:
                return 0
            a[k], a[row] = a[row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                value, rest = divmod(pivot*a[i][j]-a[i][k]*a[k][j], prev)
                assert rest == 0
                a[i][j] = value
        prev = pivot
    return sign*a[-1][-1]


def powers(xs):
    return tuple(tuple(x**j for j in range(len(xs))) for x in xs)


def valuation(n, p):
    assert n and p > 1
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def collisions(xs, p):
    """Return the number of unordered pairs through the first collision-free level."""
    assert len(xs) == len(set(xs))
    modulus = p
    result = []
    while True:
        sizes = Counter(x % modulus for x in xs)
        count = sum(comb(s, 2) for s in sizes.values())
        assert count == sum((y-x) % modulus == 0 for x, y in combinations(xs, 2))
        result.append(count)
        if not count:
            return result
        assert modulus <= max(xs)-min(xs)
        modulus *= p


def B(z):
    value, rem = divmod(z-z*z, 2)
    assert rem == 0
    return value


def divided_rows(xs):
    assert all(x % 2 for x in xs)
    return tuple((1, r, B(r)) for r in ((x-1)//2 for x in xs))


def sample():
    xs = (5, 7, 11)
    assert r'V_x=(x_i^{j-1})_{1\lei,j\len}' in equation(guide, 'eq:v-power')
    example = guide.split(r'\label{ex:odd}', 1)[1]
    v = matrix(example, 'V=')
    v2, v3 = (matrix(guide, r'V\bmod'+str(p)+'=') for p in (2, 3))
    assert v == powers(xs) and v2 == mod(v, 2) and v3 == mod(v, 3)
    assert len(set(v2)) == 1 and v3[0] == v3[2] != v3[1]
    assert v2[0][0] == 1 and (v3[1][1]-v3[0][1]) % 3 != 0
    assert det(v) == 48 == (7-5)*(11-5)*(11-7)
    assert collisions(xs, 2) == [3, 1, 0] and collisions(xs, 3) == [1, 0]
    statement = equation(guide, 'eq:v-valuation')
    for token in [r'v_p(\detV_x)', r'\sum_{k\ge1}', r'1\lei<j\len', r'x_i\equivx_j\pmod{p^k}']:
        assert token in statement, token

    # Apply the actual column operations. The inverse operations have integer entries.
    a, b, c = xs
    col = ((1, -a, a*b), (0, 1, -a-b), (0, 0, 1))
    undo_col = ((1, a, a*a), (0, 1, a+b), (0, 0, 1))
    lower = matrix(equation(guide, 'eq:v-diagonal'), r'\longrightarrow')
    assert lower == mm(v, col) == tuple((1, z-a, (z-a)*(z-b)) for z in xs)
    assert mm(lower, undo_col) == v and mm(undo_col, col) == eye(3)
    assert (c-a) == 3*(b-a)
    row = ((1, 0, 0), (-1, 1, 0), (2, -3, 1))
    undo_row = ((1, 0, 0), (1, 1, 0), (1, 3, 1))
    diag = mm(row, lower)
    assert diag == ((1, 0, 0), (0, 2, 0), (0, 0, 24))
    assert r'\diag(1,2,24)' in equation(guide, 'eq:v-diagonal')
    assert mm(undo_row, diag) == lower and mm(row, undo_row) == eye(3)
    assert det(row) == det(col) == 1
    inverse_d = tuple(tuple(Q(int(i == j), diag[i][i]) for j in range(3)) for i in range(3))
    inverse_v = mm(mm(col, inverse_d), row)
    assert mm(v, inverse_v) == mm(inverse_v, v) == eye(3)
    assert '(y-5)(y-11)/(-8)' in guide
    assert tuple(r[1] for r in inverse_v) == tuple(Q(t, -8) for t in (55, -16, 1))

    # The rational operation is done before reducing the resulting integral entries.
    w = matrix(equation(guide, 'eq:w-read'), 'W=')
    w2 = matrix(equation(guide, 'eq:w-read'), r'W\bmod2=')
    change = matrix(guide, 'W=V')
    assert mm(v, change) == divided_rows(xs) == w
    assert any(x.denominator % 2 == 0 for row in change for x in row)
    assert w2 == mod(w, 2) and det(w) == -3 and 16*det(w) == -det(v)
    assert mod(w, 3)[0] == mod(w, 3)[2] != mod(w, 3)[1]
    indicators = ((1, -1, 1), (-1, 1, 0), (0, 1, -1))
    assert mod(mm(w2, indicators), 2) == mod(mm(indicators, w2), 2) == eye(3)
    for token in ['r+B(r)-1', '1-r', '1-B(r)', '(-y^2+4y-3)/8']:
        assert token in guide, token
    for i, (z, (_, r, t)) in enumerate(zip(xs, w)):
        assert 8*t == -z*z + 4*z - 3
        assert tuple(int(d) % 2 for d in (1-r, r+t-1, 1-t)) == eye(3)[i]
    # Reducing entries leaves all the one-hot labels intact. A separate index map merges them.
    triples = tuple((i, x, x % 3) for i,x in enumerate(xs, 1))
    assert all(str(t).replace(' ', '') in local for t in triples)
    assert len(set(mod(eye(3), 2))) == 3
    assert len({x % 2 for _, x, _ in triples}) == 1
    assert len({z for _, _, z in triples}) == 2
    print('Printed V, W, reductions, reversible integer operations, selectors and three-site labels checked.')


def groups():
    counts = Counter()
    primes = (2, 3, 5, 7, 11)
    for size in range(1, 7):
        for sample_points in combinations(range(-5, 6), size):
            xs = sample_points[::2]+sample_points[1::2][::-1]
            determinant = det(powers(xs))
            assert determinant == prod(y-x for x, y in combinations(xs, 2)) != 0
            counts['groups'] += 1
            for p in primes:
                levels = collisions(xs, p)
                assert sum(levels) == valuation(determinant, p)
                # One row per residue, restricted to the first d powers,
                # gives an invertible d-by-d minor. Other rows duplicate one of these.
                residues = list(dict.fromkeys(x % p for x in xs))
                assert det(powers(residues)) % p
                counts['valuations'] += 1
    for p in primes:
        for k in (2, 4, 8):
            xs = (1, 1-p**k, 1+p**(k+1), -2*p**k)
            assert sum(collisions(xs, p)) == valuation(det(powers(xs)), p)
            counts['deeper examples'] += 1
    for xs in combinations(range(-15, 16, 2), 3):
        w = divided_rows(xs)
        assert 16*det(w) == -det(powers(xs))
        assert (det(w) % 2 != 0) == (len({x % 8 for x in xs}) == 3)
        counts['odd triples'] += 1
    assert not det(divided_rows((5, 7, 13))) % 2
    # Coincident integers are excluded from the finite valuation formula.
    assert det(powers((3, 5, 3))) == 0
    print('Signed points, prime-power collisions and odd triples:', dict(counts))


def falling(k):
    """Return low-to-high coefficients of z(z-1)...(z-k+1)/k!."""
    p = [Q(1)]
    for j in range(k):
        q = [Q(0)]*(j+2)
        for i,a in enumerate(p):
            q[i] -= a*j/(j+1)
            q[i+1] += a/(j+1)
        p = q
    return p


def bits():
    assert r'p_{2^j}(z)\equivd_j\pmod2' in equation(digits,'eq:directdigit')
    assert r'\binomujG^{u-j}\binomjeH^{j-e}' in digits
    assert r'a(u-j)+(a+\beta)j-\beta(j-e)=au+\betae' in digits
    for u in range(9):
        for e in range(u+1):
            for G in range(-2,4):
                for H in range(-3,4):
                    assert sum(comb(u,j)*G**(u-j)*comb(j,e)*H**(j-e)
                            for j in range(e,u+1))==comb(u,e)*(G+H)**(u-e)
            for j in range(e,u+1):
                a,beta=5,7
                assert a*(u-j)+(a+beta)*j-beta*(j-e)==a*u+beta*e
    assert r'\binomy{2^j}\equivd_j\pmod2' in guide
    assert r'\ref{sec:before-reduction}' in digits
    assert [comb(5,k) for k in (1,2,4)] == [5,10,5]
    assert [comb(5,k)%2 for k in (1,2,4)] == [1,0,1]
    # The units, twos and fours columns also distinguish the opening triple.
    assert [[comb(z,2**j)%2 for j in range(3)] for z in (5,7,11)] == [
        [1,0,1],[1,1,1],[1,1,0]]
    # Test every coefficient in the indeterminate Y. For each k>0, p_k
    # has no constant term. This is necessary to use the row intercept.
    p = [falling(k) for k in range(17)]
    tests = 0
    for k in range(1,len(p)):
        assert p[k][0] == 0 and p[k][k] == Q(1,factorial(k))
        for z in (0,1,2,5,7,11,19,127,2**65+7):
            for i in range(k+1):
                lhs = sum(p[k][a]*comb(a,i)*z**(a-i) for a in range(i,k+1))
                other = sum(comb(z,k-j)*p[j][i] for j in range(max(1,i),k+1))
                assert lhs-other == (comb(z,k) if i==0 else 0)
                tests += 1
    # Reducing z first loses higher bits even though the final entries are integral.
    assert comb(2,2)%2 == 1 and comb(2%2,2)%2 == 0
    print("Rational shift and all coefficients of the binomial rows:",tests)

def columns():
    assert r'\binomdey^{d-e}' in local and r'(y+Z)^d' in local
    assert '(1,5,2),(2,7,1),(3,11,2)' in local
    assert all(y%3==r for y,r in [(5,2),(7,1),(11,2)])
    assert r'(|y|\alpha+\beta)^d' in local
    assert r'|y|\alpha+\beta<1' in local
    for y, expected, num in [(5,75,21), (7,147,23), (11,363,27)]:
        terms = [prod(term) for term in product((y,1),repeat=3) if term.count(1)==1]
        assert sum(terms) == expected and y % 3 and expected % 3 == 0
        alpha, beta = Q(1,32), Q(1,2)
        ratio = y*alpha + beta
        assert ratio == Q(num,32) < 1
        total = 0
        for d in range(13):
            term = sum(comb(d, e)*(y*alpha)**(d-e)*beta**e for e in range(d+1))
            assert term == ratio**d
            total += term
            assert (1-ratio)*total == 1-ratio**(d+1)
    # At one complete period the projection can give more than the required weight.
    assert 9//3 > 9*Q(2,9)
    assert r'v_p(C_d(x;a,b))\ge\floor{d/p}\ge(d-p+1)d_p' in compact('coefficients')
    print('Three coefficient columns, geometric sums and the prime weight bound checked.')


sample()
groups()
bits()
columns()

# Direct stopping rule for the finite tests. Only the bit lengths are needed.
from fractions import Fraction as Rational
from math import ceil as ceil_ratio
for U in (1, 6, 2**70+13):
    for eps in (Rational(1,19), Rational(3), Rational(2**71)):
        t=ceil_ratio(8*(2*U+1)/eps)
        for D in (0, 1, 3, 255, 2**89-1):
            L=max((t*D).bit_length(),1)
            a0=2*L+1
            N=a0*t
            assert 1+N*D<=(a0+1)*2**L<=2**a0
            assert (1+(N*D).bit_length())*2*U<N*eps
