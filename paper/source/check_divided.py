"""Check the two bases in the wire-shift proof, including its local matrices."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod


def plus(x, y):
    assert len(x) == len(y)
    return tuple(a + b for a, b in zip(x, y))


def below(x):
    return product(*(range(a + 1) for a in x))


def nonzero(a):
    return {d: v for d, v in a.items() if v}


def mulfac(a):
    return prod(factorial(i) for i in a)


def split(total, first):
    return prod(comb(t, i) for t, i in zip(total, first))


forms = ((1, 0), (0, 1), (3, -2), (1, 1))
row = (2, -1)
col = (2, -1, -3, -4)
gap = 3


def score(weights, degree, layer):
    assert len(weights) == len(degree)
    return sum((w - gap*layer)*d for w, d in zip(weights, degree))


def direct(degrees, layers, divided):
    """Expand in the ordinary monomial basis, then change output coordinates."""
    dim = len(layers[0][0])
    table = {(0,) * dim: 1}
    for n, fs in zip(degrees, layers):
        for degree, f in zip(n, fs):
            for _ in range(degree):
                out = Counter()
                for d, c in table.items():
                    for i, a in enumerate(f):
                        if a:
                            out[d[:i]+(d[i]+1,)+d[i+1:]] += c * a
                table = nonzero(out)
    if not divided:
        return table
    denominator = prod(mulfac(d) for d in degrees)
    for d, c in table.items():
        table[d], rem = divmod(c * mulfac(d), denominator)
        assert rem == 0
    return table


@lru_cache(None)
def expand(degrees, divided):
    """At each column split the degree. At each row combine the pieces."""
    table = {(0, 0): 1}
    for n in degrees:
        for degree, (a, b) in zip(n, forms):
            out = Counter()
            for d, c in table.items():
                for i in range(degree + 1):
                    k = (i, degree - i)
                    q = plus(d, k)
                    # Ordinary column multinomial or divided row multinomial.
                    value = split(q, k) if divided else comb(degree, i)
                    out[q] += c * value * a**i * b**(degree-i)
            table = nonzero(out)
    return table


def maps(n, p, q, divided, wrong_translation=False):
    table = Counter()
    for i in below(p):
        l = tuple(t - a for t, a in zip(p, i))
        subtract = (-1)**sum(i) * (1 if divided else split(p, i))
        for D, y in expand((l, q), divided).items():
            for k in below(D):
                e = tuple(t-a for t, a in zip(D, k))
                translate = split(D, k) if not divided or wrong_translation else 1
                shifted = plus(i, k + (0, 0))
                duplicate = split(shifted, i) if divided else 1
                for d, x in expand((n, shifted), divided).items():
                    assert max((*d, *D, *shifted)) <= sum(n)+sum(p)+sum(q)
                    first = score(col,n,0) + score(col,shifted,1) - score(row,d,0)
                    second = score(col,l,1) + score(col,q,2) - score(row,D,1)
                    result = score(col,n,0) + score(col,p,1) + score(col,q,2)
                    assert first + second == result - score(row,d,0) - score(row,e,1)
                    table[d+e] += x*y*duplicate*translate*subtract
    return nonzero(table)


def main():
    z = (0, 0, 0, 0)
    one = (1, 0, 0, 0)
    key = (1, 0, 1, 0)
    assert maps(z, one, one, True)[key] == 1
    assert maps(z, one, one, True, wrong_translation=True)[key] == 3
    print("Correct divided translation gives 1. Reusing the ordinary coefficient gives 3.")
    x = tuple(f+(0, 0) for f in forms)
    y = tuple((0, 0)+f for f in forms)
    xy = tuple(f+f for f in forms)
    cases = [u for u in below((2,)*4) if sum(u) <= 2]
    for divided in (False, True):
        for n, p in product(cases, repeat=2):
            convolution = Counter()
            for d, a in expand((n,), divided).items():
                for e, b in expand((p,), divided).items():
                    total = plus(d, e)
                    shifted_price = score(col,p,1) - score(row,e,1)
                    assert shifted_price == score(col,p,0) - score(row,e,0)
                    assert shifted_price-gap*sum(e) == score(col,p,1)-score(row,e,0)
                    convolution[total] += a*b*(split(total, d) if divided else 1)
            assert nonzero(convolution) == expand((n, p), divided)
            assert nonzero(convolution) == direct((n, p), (forms, forms), divided)
            for q in cases:
                result = maps(n, p, q, divided)
                assert result == direct((n, p, q), (x, y, xy), divided)
                assert all(sum(d[2:]) >= sum(p) for d in result)
                kept = {d: c for d, c in result.items() if sum(d[2:]) == sum(p)}
                target = {d+e: a*b for d, a in expand((n, q), divided).items()
                          for e, b in expand((p,), divided).items()}
                assert kept == target
        print(("Divided" if divided else "Ordinary"), len(cases)**2,
              "convolutions and", len(cases)**3, "three-layer arrays with degree cuts and scores")
    # The weight of letter j is exp(-a_j/d). Duplicate letters may
    # have equal weights and a negative deduction gives weight above 1.
    cases = 0
    for weights in [(1, Fraction(1, 2), Fraction(1, 8)),
                    (1, 1, 1), (2, 1, Fraction(1, 3)), (Fraction(2, 7),)]:
        for n in range(1, 7):
            words = list(product(range(len(weights)), repeat=n))
            for group_by in ("product", "counts", "individual"):
                groups = Counter()
                common = {}
                for word in words:
                    weight = prod(weights[i] for i in word)
                    if group_by == "product":
                        g = weight
                    elif group_by == "counts":
                        g = tuple(word.count(i) for i in range(len(weights)))
                    else:
                        g = word
                    assert common.setdefault(g, weight) == weight
                    groups[g] += 1
                terms = [m*common[g] for g,m in groups.items()]
                assert max(terms) <= sum(terms) <= len(terms)*max(terms)
                assert sum(terms) == sum(weights)**n
                if len(terms) == 1:
                    assert max(terms) == sum(terms)
                cases += 1
    print(cases, "weighted word counts with fixed group charges")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    main()
