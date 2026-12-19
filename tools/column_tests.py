"""Two binary sites. Reproduce the input selection in tools/Verification/Columns.lean.

The catalogue and the finite input programs are given. This checks the
column test on those data. It does not construct the catalogue of the RH proof.
"""
from fractions import Fraction
from itertools import product
from math import comb, prod

LETTERS = tuple(product(range(2), repeat=2))
# Rows are written in the order (0,0), (0,1), (1,0), (1,1).
E = (1, 0, 0, 0)
I = (1, 0, 0, 1)
D = (2, 0, 0, 1)


def power(matrix, words):
    return [Fraction(prod(matrix[2*a + b] for a, b in word)) for word in words]


def columns(matrix, words):
    """Sum source entries for each pair of local count vectors."""
    data = {}
    for source, value in zip(words, power(matrix, words)):
        for j, target in enumerate(words):
            # Sorting the pairs at each site records their multiplicities.
            sig = tuple(tuple(sorted((a[t], b[t]) for a, b in zip(source, target)))
                        for t in range(2))
            if sig not in data:
                data[sig] = [Fraction(0)] * len(words)
            data[sig][j] += value
    return list(data.values())


def solve(cols, rhs):
    """Return the rank and whether rhs is in the span. Use exact rationals."""
    rank = 0
    while cols:
        v, cols = cols[0], cols[1:]
        i = next((i for i, x in enumerate(v) if x), None)
        if i is None:
            continue
        rank += 1

        def reduce(w):
            return [x - y * w[i] / v[i] for x, y in zip(w, v)]

        cols = [reduce(w) for w in cols]
        rhs = reduce(rhs)
    return rank, not any(rhs)


def run(matrix, r):
    words = list(product(LETTERS, repeat=r))
    cols = columns(matrix, words)
    assert len(cols) == comb(r+3, 3)**2
    return solve(cols, power(I, words))


def trial(length, expected_power):
    # Two binary sites on both sides give 2*4 local pair coordinates
    # and 2 binary input coordinates. The leaf degree is only one.
    d = max(1, 2*4 + 2)
    k = 5  # 1 + 2 log_2(4)
    m = next(i for i in range(1, expected_power+1)
             if (i+1)**(8*k*d) <= 2**(length*i))
    assert m == expected_power
    catalogue = [E, I, D]
    target = next(i for i, v in enumerate(catalogue) if any(v) and run(v, m)[1])

    # For a split leaf count the tags, the two sign indices and the
    # r+1 choices of how many factors come from the first summand.
    # These are pre-filter counts, including duplicates and zero rows.
    size = sum(comb(r+3, 3)**2 * (r+1)**3 for r in {1, m})
    print(f"J={length}, m={m}, source={['E','I','D'][target]}, "
          f"indices per place {len(catalogue)*size} -> {size}")
    return target, size


if __name__ == "__main__":
    for name, a, want in [("E", E, (9, False)), ("I", I, (10, True))]:
        first, second = run(a, 1), run(a, 2)
        print(f"{name}: (rank, contains target) {first}, {second}")
        assert first == (4, True) and second == want
    assert trial(320, 2) == (1, 2828)
    assert trial(400, 1) == (0, 128)
