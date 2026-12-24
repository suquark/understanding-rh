"""Integer tests for the translated rows and their multiplicities in Sections 10 and 12.

These small tables test identities outside the size range of the theorem.
Run with python3 -B check_row_identity.py. No input or external dependencies.
"""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from collections import Counter
from itertools import product
from math import comb
from random import Random

rng = Random(1928701)
totals = Counter()


# Independent bivariate polynomial arithmetic over Z[T,U]. U records a displacement before truncation.
def plus(*terms):
    out = Counter()
    for poly in terms:
        out.update(poly)
    return {i: n for i, n in out.items() if n}


def scale(c, poly):
    return {i: c*n for i, n in poly.items() if c*n}


def times(*terms):
    out = {(0, 0): 1}
    for poly in terms:
        a = Counter()
        for (i, j), n in out.items():
            for (k, l), m in poly.items():
                a[i+k, j+l] += n*m
        out = {i: n for i, n in a.items() if n}
    return out


def power(poly, k):
    return times(*[poly]*k)


one, T, U = [{idx: 1} for idx in ((0, 0), (1, 0), (0, 1))]


def mon(i=0, j=0, c=1):
    return {(i, j): c} if c else {}


def shift(poly, step):
    zt = plus(T, step)
    return plus(*(times(mon(j=j, c=c), power(zt, i))
                  for (i, j), c in poly.items()))


def read(table, poly, A=0, order=None):
    """Apply the scalar functional in T and (if requested) truncate in U."""
    return sum(c * table[n] * A**k for (n, k), c in poly.items()
               if order is None or k <= order)


def collapse(poly, A, order):
    """Extract the entire polynomial multiplying the scalar row entries."""
    out = Counter()
    for (n, k), c in poly.items():
        if k <= order:
            out[n] += c * A**k
    return {n: c for n, c in out.items() if c}


# Baseline scalar arithmetic. No calls to polynomial routines in these functions.
def translate(rows, c):
    return [sum(comb(n, a) * c**(n-a) * v for a, v in enumerate(rows[:n+1]))
            for n in range(len(rows))]


def coeff(r, K):
    return [sum((-1)**(n-a) * comb(r, a) * comb(r-a, n-a)
                for a in range(K, n+1)) for n in range(r+1)]


def original(s, x, A, gamma, K, d):
    r = len(s)-1
    D = translate(s, -gamma*x-A)
    assert translate(D, gamma*x+A) == s
    assert translate(D, gamma*x) == translate(s, -A)
    V = [sum(comb(n, k) * A**k * D[n-k] for k in range(min(n, d)+1))
         for n in range(r+1)]
    shifted = translate(s, -A)
    loss = [-sum(comb(n, k) * A**k * shifted[n-k] for k in range(d+1, n+1))
            for n in range(r+1)]
    assert translate(V, gamma*x) == [v+u for v, u in zip(s, loss)]
    b = coeff(r, K)
    bx = [sum(b[n] * comb(n, i) * x**(n-i) for n in range(i, r+1))
          for i in range(r+1)]
    G = sum(gamma**(r-n) * (b[n]*s[n]-bx[n]*V[n]) for n in range(K, r+1))
    B = sum(gamma**(r-n) * bx[n] * V[n] for n in range(1, K))
    Y = sum(gamma**(r-n) * b[n] * loss[n] for n in range(K, r+1))
    return D, V, loss, G, B, Y


def case(m, late, gamma, x, y, A, free, ub, bb, ba, ua, printed=None):
    d = m-1 if late else 0
    K, r = m+d, m+3*d
    lam, L = gamma**r, gamma*x+A
    assert len(free) == r-1 and x in (0, 1) and y in (0, 1)
    s = [y] + free + [0]
    D, V, loss, G, B, Y = original(s, x, A, gamma, K, d)
    vb, va = ub-G+lam*x*y, ua-G+lam*x*y
    e, f = ub-ua, ba-bb
    assert e == vb-va and f == (x*y-bb)-(x*y-ba)
    assert ub+Y == vb+B and ua+Y == va+B

    # Expand the binomial tail by literal products. U remains indeterminate.
    Xm = plus(mon(c=gamma), scale(-1, T))
    F = plus(*(scale(comb(r, a), times(power(T, a), power(Xm, r-a)))
               for a in range(K, r+1)))
    assert all(K <= n <= r and not j for n, j in F)
    change = plus(shift(F, mon(c=gamma)), scale(-1, F))
    low = {ij: c for ij, c in change.items() if 1 <= ij[0] < K}
    E = {ij: c for ij, c in change.items() if ij[0] >= K}
    assert change == plus(mon(c=lam), low, E)
    assert all(K <= n < r for n, _ in E)
    if late:
        assert r == 2*K-1 and low == {}
        reflected = plus(*(scale(c, power(Xm, n)) for (n, _), c in F.items()))
        assert plus(F, reflected) == mon(c=lam)
        assert E == {ij: -2*c for ij, c in F.items() if ij[0] % 2 == 0}
    else:
        assert F == mon(m) and not E and D == V
    Fx = shift(F, mon(c=gamma*x))
    assert Fx == plus(F, scale(x, change))
    assert Fx.get((0, 0), 0) == x*lam and Fx[r, 0] == F[r, 0]
    assert G == read(s, F)-read(V, F)-x*read(V, E)
    assert B == x*read(V, low) and (not late or B == 0)

    # Truncate before applying the row functional. The retained coefficients
    # of D[1],...,D[m-1] account for B, and D[r] has a fixed coefficient.
    expanded = shift(F, plus(mon(c=gamma*x), U))
    c = collapse(expanded, A, d)
    assert c.get(0, 0) == lam*x and c[r] == F[r, 0]
    assert sum(c.get(i, 0)*D[i] for i in range(1, m)) == B
    assert not late or not any(c.get(i, 0) for i in range(1, m))
    assert G == read(s, F) - sum(c.get(i, 0)*D[i] for i in range(m, r+1))
    assert read(D, expanded, A, d) == read(V, Fx) == read(s, F)+Y
    unshifted = shift(F, plus(mon(c=-A), U))
    tail = {ik: b for ik, b in unshifted.items() if ik[1] > d}
    assert all(i <= r-d-1 for i, _ in tail)
    assert read(s, unshifted, A) == read(s, F)
    assert Y == -read(s, tail, A) == B+lam*x*y-G
    # Vary the final d+1 entries independently of their role in S(F).
    changed = s[:r-d]+[t+37+i for i, t in enumerate(s[r-d:])]
    assert -read(changed, tail, A) == Y
    totals['independent tail checks'] += 1

    # The same formal displacement works in every row. Test coefficients,
    # as well as the inverse, a scalar split and the shift by the bit.
    Lminus = rng.randrange(-13, 14)
    high = L-Lminus
    for n in range(r+1):
        for arg in (0, L, high, gamma*x, -7):
            assert read(D, power(plus(T, mon(c=arg)), n)) == read(
                s, power(plus(T, mon(c=arg-L)), n))
            totals['entry_equalities'] += 1
        assert V[n] == read(D, power(plus(T, U), n), A, d)
        disp = power(plus(T, mon(c=-A), U), n)
        assert loss[n] == read(s, disp, A, d)-s[n]
        assert all(i <= n-d-1 for i, k in disp if k > d)
        if n:
            assert D[n] == read(s, power(plus(T, mon(c=-Lminus)), n)) - sum(
                comb(n, a) * high**(n-a) * D[a] for a in range(n))
        poly = power(plus(T, U, mon(c=-L)), n)
        for j in range(n+1):
            assert comb(n, j) * D[n-j] == sum(
                c*s[a] for (a, k), c in poly.items() if k == j)
            totals['formal_prime_coefficients'] += 1
        for a in range(n):
            for order in range(1, min(n, m)+1):
                assert order-(n-a) <= min(a, m)
                totals['tag_index_bounds'] += 1
        if n >= K:
            for k in range(d+1):
                assert n-k >= m
                if n-k == r:
                    assert n == r and not k and (n, 0) not in E
                totals['terms above the degree cutoff'] += 1

    # Independent majorants. This Dstar bounds the given small s and D.
    # It is unrelated to the large production parameters of Section 10.
    Q = max(2, A+1)
    Dstar = max(Q, *(abs(t) for v in (s, D) for t in v))
    assert sum(abs(v) for v in coeff(r, K)) <= 3**r
    for n in range(K, r+1):
        upper = sum(comb(n, k) * Q**k * (2*gamma*Dstar)**(n-k)
                    for k in range(d+1, n+1))
        assert abs(loss[n]) <= upper <= (3*Dstar)**n * gamma**(n-d-1)
    assert abs(Y) <= (9*Dstar)**r * gamma**(r-d-1)
    assert abs(B) <= (2*Dstar)**r * gamma**(r-d)
    assert abs(G-lam*x*y) <= (11*Dstar)**r * gamma**(r-d)

    # At short positions deliberately change every intermediate representative.
    # Late positions use no intermediate read.
    M = 2*lam
    Br = 0
    if not late:
        q = {}
        for i in range(1, m):
            w = 2*gamma**(r-i)
            Yi = w*(read(s, power(plus(T, mon(c=-A)), i))-s[i])
            Bi = x*sum(comb(i, k)*q[k] for k in range(1, i))
            qi = (w*s[i]+Yi-Bi) % M
            assert qi == (w*D[i]) % M and qi//w == D[i] % gamma**i
            q[i] = qi+M*rng.randrange(-9, 10)
            half, rem = divmod(comb(m, i), 2)
            assert rem == 0
            Br += x*half*q[i]
            totals['inner_reads'] += 1
    else:
        assert not B and (ub+Y) % M == vb % M and (ua+Y) % M == va % M
        totals['terminal-only reads'] += 2
    assert Br % M == B % M
    upper, lower = (ub+Y) % M, (ua+Y) % M
    assert upper == (vb+Br) % M and lower == (va+Br) % M
    e0 = (upper-lower) % M
    assert e0 == e % M
    j = printed[0] if printed else lam.bit_length()-1+rng.randrange(4)
    assert 2**j % lam == 0
    o = f-2*(e//M)
    zpair = 2**j*f-(2**j//lam)*e
    assert zpair == (2**j//lam)*(G-ub+va)-2**j*(bb+x*y-ba)
    assert o % 2 == f % 2 and zpair == 2**j*o-(2**j//lam)*e0
    if printed:
        assert printed == (j, o, zpair)
    totals['long' if late else 'short'] += 1
    return G, Y, B, (vb, va), (upper, lower), e0


def check_late_boundary():
    """Distinguish the allowed terminal information from all earlier rows."""
    s = [1, 0, 0, 3, 0, 0]
    D, V, last, G, B, Y = original(s, 1, 1, 2, 3, 1)
    assert (G, Y, B) == (18, 14, 0)
    # With d = 1 the last Y uses exactly s_0 through s_3. Varying x
    # or s_4 must leave the answer unchanged. Changing s_3 need not.
    for x in (0, 1):
        for s4 in (-120, 0, 1, 19):
            before = s[:4]+[s4, 0]
            assert original(before, x, 1, 2, 3, 1)[-1] == Y
            before[3] += 1
            assert original(before, x, 1, 2, 3, 1)[-1] != Y
    assert last[3:] == [2, -3, -26]
    # Neither omitting A nor changing its sign gives the right residues.
    for A in (0, -1):
        wrong = original(s, 1, A, 2, 3, 1)[-1]
        assert (21+wrong) % 64 != 35
    # Using truncation toward zero for a negative e would leave −1
    # instead of the least nonnegative remainder 7.
    q, residue = divmod(-9, 8)
    assert (q, residue) == (-2, 7)
    assert 4-2*(-(9//8)) != 4-2*q and 4*(4-2*q)-residue == 25


def main():
    checks = [case(2, False, 2, 1, 1, 1, [s1], 13, 0, 4, 4, (2, 2, 7)) for s1 in (5, 4)]
    checks.append(case(2, True, 2, 1, 1, 1, [0, 0, 3, 0], 21, 0, 1, 1, (6, 1, 24)))
    checks.append(case(2, False, 2, 1, 1, 1, [5], 4, 0, 4, 13, (2, 8, 25)))
    assert checks == [(21, -9, 8, (-4, -13), (4, 3), 1), (15, -7, 4, (2, -7), (6, 5), 1),
                      (18, 14, 0, (35, 15), (35, 15), 20), (21, -9, 8, (-13, -4), (3, 4), 7)]
    print("G, Y, B, (v_beta,v_alpha), common residues, e0", checks)
    assert checks[1][4] != tuple(v % 8 for v in checks[1][3])
    E2 = -checks[0][-1]
    E6 = -2*((-checks[2][-1]) % 64)
    c2, r2 = divmod(7-E2, 4)
    c6, r6 = divmod(-24-E6, 64)
    assert (r2, r6, c2, c6, E2, E6) == (0, 0, 2, 1, -1, -88)
    assert 7-24 == -17 and 4*c2 + 64*c6 == 72 and -17-72 == E2 + E6 == -89
    # A falling factorial would lower the number of factors at a prime.
    falling = times(T, plus(T, mon(c=-2)))
    assert plus(shift(falling, mon(c=2)), scale(-1, falling)) == mon(1, 0, 4)
    assert shift(falling, U)[0, 1] == -2
    for x, y, A, a, b, c in product(range(2), range(2), range(2),
                                  range(4), range(4), range(4)):
        case(4, False, 2, x, y, A, [a, b, c], 7, 0, 4, 19)
    for m, late, gamma, loops in [(8, False, 2, 20), (2, True, 4, 40),
                                  (4, True, 16, 12), (4, True, 2**25, 4)]:
        r = 4*m-3 if late else m
        for _ in range(loops):
            free = [rng.randrange(100) for _ in range(1, r)]
            case(m, late, gamma, rng.randrange(2), rng.randrange(2),
                 rng.randrange(m**2 if late else 2), free, 23, 3, 0, 5)
    print("counts", dict(totals))


if __name__ == '__main__':
    main()
