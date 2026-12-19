"""Recover a candidate conjugate pair from four Taylor coefficients, then check a disk.
All arithmetic that enters a bound uses Python integers. No stored zeros or zeta library.
Run with Python 3.10 or newer, in normal mode. The script has no external dependencies.
"""
from math import comb, factorial, isqrt
from sys import flags

if flags.optimize:
    raise SystemExit("Run Python without -O. The checks use assertions.")

BITS = 2304
Q = 1 << BITS
ZERO = (0, 0)
ONE = (Q, Q)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def neg(x):
    return -x[1], -x[0]


def sub(x, y):
    return add(x, neg(y))


def times(x, k):
    a, b = x
    return (a*k, b*k) if k >= 0 else (b*k, a*k)


def over(x, k):
    assert k > 0
    return x[0] // k, -((-x[1]) // k)


def rat(n, d=1):
    return over((n*Q, n*Q), d)


def mul(x, y):
    a, b = x
    c, d = y
    if a >= 0 and c >= 0:
        return over((a*c, b*d), Q)
    r = (a*c, a*d, b*c, b*d)
    return over((min(r), max(r)), Q)


def div(x, y):
    if y[1] < 0:
        return div(neg(x), neg(y))
    assert y[0] > 0, "Increase BITS to separate the divisor from zero"
    return min((x[0]*Q)//d for d in y), max(-((-x[1]*Q)//d) for d in y)


def root(x):
    assert x[0] > 0
    return isqrt(x[0]*Q), 1+isqrt(x[1]*Q)


def mag(x):
    return max(abs(x[0]), abs(x[1]))


def widen(x, k):
    return x[0]-k, x[1]+k


def log_ratio(a, b):
    """Enclose log((b+a)/(b-a)) with 0 <= a/b <= 1/3."""
    assert 0 <= 3*a <= b and b > 0
    v = rat(a, b)
    k, r = 1, ZERO
    while v[1] > 1:
        r = add(r, over(times(v, 2), k))
        v = over(times(v, a*a), b*b)
        k += 2
    # Remaining positive terms sum to at most 2 v/(1-1/9).
    return r[0], r[1] + 3*v[1]


def logarithms(n):
    """Trial division and log p = k log 2 + log(p / 2^k)."""
    log2 = log_ratio(1, 3)
    tab = [None, ZERO]
    for i in range(2, n+1):
        for p in range(2, isqrt(i)+1):
            if i % p == 0:
                tab.append(add(tab[p], tab[i//p]))
                break
        else:
            k = i.bit_length()-1
            tab.append(add(times(log2, k), log_ratio(i-(1 << k), i+(1 << k))))
    return tab


def euler_polynomial(n, degree, logs):
    """Coefficients of the first n Euler terms of eta(2-z), through z^degree."""
    out = [ZERO]*(degree+1)
    denominator = 1 << n
    numerator = denominator
    for j in range(1, n+1):
        numerator -= comb(n, j-1)
        c = rat(numerator, denominator*j*j)
        op = add if j % 2 else sub
        out[0] = op(out[0], c)
        for k in range(1, degree+1):
            c = over(mul(c, logs[j]), k)
            out[k] = op(out[k], c)
    assert numerator == 1
    return out


def logarithmic_derivative(a):
    """Formal division of a' by a."""
    b = []
    for k in range(len(a)-1):
        u = times(a[k+1], k+1)
        for i in range(1, k+1):
            u = sub(u, mul(a[i], b[k-i]))
        b.append(div(u, a[0]))
    return b


def counts(n, k, logs, trivial=10):
    """Taylor coefficients of -zeta'/zeta(2-z), after explicit pole removal."""
    assert k+1 < n <= BITS
    partial = euler_polynomial(n, k+1, logs)
    eta = [widen(x, 1 << (BITS + j+1 - n)) for j, x in enumerate(partial)]
    # h(z) = 1 - 2^(z-1)
    h = [rat(1, 2)]
    v = h[0]
    for j in range(1, k+2):
        v = over(mul(v, logs[2]), j)
        h.append(neg(v))
    f = logarithmic_derivative(eta)
    g = logarithmic_derivative(h)
    for j in range(k+1):
        a = sub(sub(f[j], g[j]), ONE)
        for r in range(1, trivial+1):
            a = add(a, rat(1, (2+2*r)**(j+1)))
        yield a


def estimate(f, k, alpha=1):
    """Map the two roots xi to 1 + alpha - alpha / xi, keeping Im s > 0."""
    # Common rescaling avoids unnecessary loss when forming the determinants.
    a, b, c, d = [times(y, 1 << (3*k)) for y in f[k:k+4]]
    det = sub(mul(a, c), mul(b, b))
    assert det[1] < 0
    p = div(sub(mul(a, d), mul(b, c)), det)
    q = div(sub(mul(b, d), mul(c, c)), det)
    return (sub(rat(1+alpha), div(times(p,alpha), times(q, 2))),
            div(times(root(sub(times(q, 4), mul(p, p))),alpha), times(q, 2)))


def rounded(x, digits):
    """Return the common nearest decimal numerator of an entire interval."""
    low, high = [(2*i*10**digits+Q)//(2*Q) for i in x]
    assert low == high
    return low


def decimal(n, d):
    assert n >= 0
    a, b = divmod(n, 10**d)
    return str(a) + '.' + str(b).zfill(d)


def cmul(a, b):
    x, y = a
    v, w = b
    return sub(mul(x, v), mul(y, w)), add(mul(x, w), mul(y, v))


def cadd(a, b):
    return add(a[0], b[0]), add(a[1], b[1])


def verify_disk(re, im, den, logs):
    """Check eta and eta' at the proposed centre and a Rouche inequality."""
    n, k = 256, 460
    assert den > 0 and 3*den <= 8*re <= 5*den and 0 < im <= 14*den+den//2
    # |s-centre|<=1/8 implies Re(s)>=1/4 and |Im(s)|<=15.
    assert (2*den-re)**2 + im**2 <= (16*den)**2
    assert logs[n][1] < 6*Q
    z = (rat(2*den-re, den), rat(-im, den))
    polynomial = euler_polynomial(n, k, logs)
    a = b = (ZERO, ZERO)
    for value in reversed(polynomial):
        b = cadd(cmul(b, z), a)
        a = cadd(cmul(a, z), (value, ZERO))
    # Uniform Euler error 2^(50-n). The derivative costs a factor of 8.
    # For the finite sum's Taylor tails, |z log j|<=96, sum j^-2 <= 2.
    assert (k+1) >= 2*96
    value_error = (1 << (BITS+50-n)) + rat(4*96**(k+1), factorial(k+1))[1]
    slope_error = (1 << (BITS+53-n)) + rat(24*96**k, factorial(k))[1]
    value = mag(a[0]) + mag(a[1]) + value_error
    slope = max(max(x[0], -x[1], 0) for x in b) - slope_error
    assert value < Q >> 85
    assert slope > Q >> 1
    radius = 1 << 80
    # Uniform |eta|<=2^50 on the larger disk.
    assert (1 << 50)*64*Q < (slope-value*radius)*(radius-8)
    return 'certified: |eta| < 2^-85, |eta prime| > 1/2, one zero in radius 2^-80'


def main():
    n, k = 1400, 200
    logs = logarithms(n)
    coeff = list(counts(n, k+3, logs))
    print('order  real part                    positive imaginary part')
    for j in [12, 24, 48, 96, 144, 200]:
        x, y = estimate(coeff, j)
        print(str(j).rjust(5), *[decimal(rounded(v, 22), 22) for v in (x, y)])
    digits = 28
    re, im = [rounded(v, digits) for v in (x, y)]
    print('centre', decimal(re, digits), '+', decimal(im, digits), 'i')
    print(verify_disk(re, im, 10**digits, logs))


if __name__ == '__main__':
    main()
