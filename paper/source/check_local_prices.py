"""Additional tests for finite price bounds and the recovery of local wire prices.
Here shifts are indexed by two planar coordinates. The article instead
uses a coordinate per site. The shared choice of shift is the same test.

Prices are in bits. The finite rows below test the inequalities used by
the argument. They do not purport to define prices on every tensor.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import lcm

if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")


def check_caps():
    # A finite menu with the third price equal to the sum of the first two.
    h = F(1, 8)
    rows = [tuple(F(a, 16) for a in row)
            for row in [(5, 3, 8), (1, 9, 10), (9, 1, 10)]]
    d = len(rows[0])

    def fits(row, caps):
        return all(x <= c for x, c in zip(row, caps))

    def feasible(caps):
        return any(fits(row, caps) for row in rows)

    grid = product([i*h for i in range(6)], repeat=d)
    caps = min(filter(feasible, grid), key=sum)
    assert caps == (3*h, 2*h, 4*h)
    for j in range(d):
        lower = list(caps)
        lower[j] -= h
        assert not feasible(lower)
    for row in rows:
        if fits(row, caps):
            assert all(c-h < x <= c for x, c in zip(row, caps))

    # A drop of only (d-1)h would tie the old sum.
    new = (caps[0]+h, caps[1]+h, caps[2]-d*h)
    assert sum(new) == sum(caps)-h and not feasible(new)
    tie = (caps[0]+h, caps[1]+h, caps[2]-(d-1)*h)
    assert sum(tie) == sum(caps)

    # Enumerate possible nonnegative prices on a primitive column of
    # norm 2. Test the strict trigger and the error when it does not fire.
    m, lam = 2, F(1, 4)
    counts = Counter()
    for d in range(1, 5):
        for c, a, b in product([j*h for j in range(9)], repeat=3):
            if max(a, b) > c+2*h:
                continue
            left = lam + (a+2*h) + (b+2*h)
            threshold = m*(c-d*h)
            if left < threshold:
                assert c-d*h > 0
                assert (c-d*h)+(d-1)*h == c-h
                counts["drop"] += 1
            else:
                assert m*c-a-b <= lam+m*(d+2)*h
                counts["keep"] += 1
                counts["tie"] += int(left == threshold)
    assert min(counts[k] for k in ("drop", "keep", "tie")) > 0
    print("Cap tests", dict(sorted(counts.items())))


def below_power(n, exponent):
    """Compare log2(n) < exponent exactly, including at equality."""
    return n ** exponent.denominator < 2 ** exponent.numerator


def check_preservation():
    # The entries are the four entries of a two by two rational matrix.
    # Rank two costs the distance in bits. Rank one costs zero.
    h, m, R = F(1, 8), 2, 64
    def H(entries, distance):
        a, b, c, d = entries
        return distance if a*d != b*c else 0

    columns = [((F(2, 3), 0, 0, F(1, 5)), (10, 0, 0, 3)),
               ((F(1, 3), 0, F(2, 3), 0), (1, 0, 2, 0))]
    for Y, expected in columns:
        den = lcm(*(e.denominator for e in Y))
        B = tuple(int(e*den) for e in Y)
        assert B == expected and any(B)
        norm = sum(map(abs, B))
        c = H(Y, F(1))
        assert H(B, F(1)) == c
        # lambda = 1. Identity expansion at each prime costs R*c.
        assert below_power(norm, R*h/2)
        assert below_power(norm, m*R*(c+h) - m*R*(c+h/2))
        assert H(Y, F(1)) <= H(B, F(R))/R <= c+h
        assert R*H(B, F(1, R)) <= c and R*H(B, F(1)) <= R*c
    assert not below_power(13, 14*m*h)
    assert not below_power(16, R*h/2)

    # A convex scalar profile shows why one rescales the row.
    def f(t):
        return max(0, t-1)

    def Q(t):
        return R*f(F(t, R))

    assert f(R) > R*f(1) and Q(R) == R*f(1)
    for t in (F(0), F(1, 2), F(1), F(2), F(R)):
        assert Q(t) <= f(t)
    print("Preservation for cleared norms 13 and 3, including a zero cap")


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def chains(K, v):
    assert v != (0, 0)
    square = set(product(range(K), repeat=2))
    groups = []
    for z in sorted(square):
        if add(z, (-v[0], -v[1])) in square:
            continue
        group = []
        while z in square:
            group.append(z)
            z = add(z, v)
        groups.append(group)
    assert Counter(z for group in groups for z in group) == Counter(square)
    a, b = map(abs, v)
    assert len(groups) == K*K-max(K-a, 0)*max(K-b, 0)
    assert len(groups) <= K*(a+b)
    return groups


def check_chains():
    # Include an auxiliary site of denominator three in the common grid.
    a = (F(-1, 2), F(1, 2))
    ends = [(0, F(1, 2)), (0, 0), (-1, F(3, 2)), (F(-1, 2), 0),
            (F(-1, 3), F(1, 3))]
    sites = [a, *ends, (F(1, 3), F(-1, 6))]
    N0 = lcm(*(w.denominator for site in sites for w in site))
    assert N0 == 6
    lengths = Counter()
    for q in (1, 2, 3):
        K = q*q
        shifts = list(product(range(K), repeat=2))
        for b in ends:
            v = tuple(N0*(y-x) for x, y in zip(a, b))
            assert all(w.denominator == 1 for w in v)
            groups = chains(K, tuple(map(int, v)))
            for group in groups:
                n = len(group)
                lengths[n] += 1
                edges = [(add(a, (F(i, N0), F(j, N0))),
                          add(b, (F(i, N0), F(j, N0)))) for i, j in group]
                assert all(u[1] == w[0] for u, w in zip(edges, edges[1:]))
                start, stop = edges[0][0], edges[-1][1]
                assert all(stop[i]-start[i] == n*(b[i]-a[i]) for i in range(2))
            assert sum(map(len, groups)) == len(shifts)
    assert sorted(map(len, chains(4, (1, -1)))) == [1, 1, 2, 2, 3, 3, 4]
    for n in lengths:
        # Each short wire contributes two diagonal entries of value 1.
        # Matching consecutive bits must leave each endpoint pair once.
        counts = Counter((w[0], w[-1]) for w in product((0, 1), repeat=n)
                         if all(i == j for i, j in zip(w, w[1:])))
        assert counts == {(0, 0): 1, (1, 1): 1}
    print("Translated chains by length", dict(sorted(lengths.items())))


def check_common_translate():
    # T joins 0 to 1/2 and I joins 1/2 to 1. All copies lie horizontally.
    # In units of 1/2, the local metric at p collapses one horizontal
    # interval. Projection onto this axis is nonexpanding.
    q, N0, lam = 2, 2, F(1, 3)
    K = q*q
    skipped = {2: 0, 3: 2}

    def price(p, left, right):
        return F(right-left-int(left <= skipped[p] < right), N0)

    def losses(j):
        return {p: [F(1, N0)-price(p, j+i, j+i+1) for i in (0, 1)]
                for p in skipped}

    groups = chains(K, (1, 0))
    J = len(groups)
    assert J == K
    total = 0
    for p in skipped:
        total += sum(losses(j)[p][0] for j in range(K))*K
        for group in groups:
            left, right = group[0][0]+1, group[-1][0]+2
            long_loss = F(right-left, N0)-price(p, left, right)
            assert 0 <= sum(losses(j)[p][1] for j, _ in group) <= long_loss
            total += q*long_loss
    scores = [sum(t+q*w for t, w in losses(j).values()) for j in range(K)]
    assert scores == [F(1, 2), 1, F(1, 2), 0]
    # log2 ||A||_1 is K^2 + qJ since T and each long wire have norm 2.
    assert K*sum(scores) <= total == lam*(K*K+q*J) == 8
    mean = sum(scores)/K
    assert mean == lam*(1+F(1, q)) == F(1, 2)
    good = [j for j, score in enumerate(scores) if score <= mean]
    assert good == [0, 2, 3]
    for j in good:
        assert sum(t for t, _ in losses(j).values()) <= mean
        assert all(0 <= w <= mean/q for _, w in losses(j).values())

    # Two individually good columns do not authorize mixing the primes.
    assert losses(0)[2][0]+losses(2)[3][0] == 1 > mean
    # Minimizing only the target can violate the wire allowance.
    assert sum(t for t, _ in losses(1).values()) == 0
    assert losses(1)[3][1] > mean/q
    # Also request the product of T and an auxiliary bit on [1, 3/2].
    # At 3 the good columns 0 and 2 each give this product price 1/2.
    # Maximizing the two factors separately would give 1 instead.
    pairs = [(price(3, j, j+1), price(3, j+2, j+3)) for j in (0, 2)]
    assert pairs == [(F(1, 2), 0), (0, F(1, 2))]
    assert max(x+y for x, y in pairs) == F(1, 2)
    assert sum(map(max, zip(*pairs))) == 1
    print("Joint scores 1/2, 1, 1/2, 0. Mixed target loss 1 exceeds 1/2.")


if __name__ == "__main__":
    check_caps()
    check_preservation()
    check_chains()
    check_common_translate()
