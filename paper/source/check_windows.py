"""Prime selections on a whole window and strict depth margins."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as Q
from itertools import product


def orders(main, earlier, m):
    primary = set().union(*main)
    secondary = set().union(*earlier)
    if primary & secondary:
        raise ValueError("The same prime occurs in both bands of a window.")
    order = {p: m for p in primary} | {p: 1 for p in secondary}
    return order, [a | b for a, b in zip(main, earlier, strict=True)]


def coefficients(n, selected):
    # Return the coefficient of log(p) for every prime in this row.
    return {p: n[p] * Q(p-1, p*p) for p in selected}


mult, lists = orders([{5}, {5}], [{7}, set()], 3)
assert [coefficients(mult, s) for s in lists] == [
    {5: Q(12, 25), 7: Q(6, 49)}, {5: Q(12, 25)}]
try:
    orders([{7}, set()], [set(), {7}], 5)
except ValueError:
    pass
else:
    raise AssertionError("A cross-sample conflict went undetected.")

# Three samples, including the endpoints. A prime can be absent at any sample.
primes = (7, 11, 13)
verified = 0
for labels in product((0, 1, 5), repeat=9):
    mrows = [dict(zip(primes, labels[k:k+3])) for k in range(0, 9, 3)]
    main = [{p for p in primes if row[p] == 5} for row in mrows]
    earlier = [{p for p in primes if row[p] == 1} for row in mrows]
    fixed = all(len({row[p] for row in mrows} - {0}) <= 1 for p in primes)
    try:
        n, selected = orders(main, earlier, 5)
    except ValueError:
        assert not fixed
        continue
    assert fixed
    for row, used in zip(mrows, selected, strict=True):
        assert {p: n[p] if p in used else 0 for p in primes} == row
    verified += 1
assert verified == (2 * 2**3 - 1)**3
amps = (Q(1, 2), Q(1, 5), Q(1, 16))
assert min(Q(3, 4) - Q(11, 10) * a for a in amps) == Q(1, 5)
assert [Q(4, 5)*old - Q(11, 10)*a for old, a in zip(amps, amps[1:])] == [
    Q('0.18'), Q('0.09125')]
print("Prime selections and fixed orders: 19683 tables tested,", verified,
      "consistent. The example and all certificate margins agree.")

from fractions import Fraction as F

for l,r in [(1,F(129,128)),(F(513,512),F(515,512))]:
    assert l*(1+F(13,4*16**2))>=r
    assert (l+r)/2==F(257,256)
assert (1+F(3,16))*10+160==F(1375,8)
assert (1+F(3,16))*10-160==F(-1185,8)
assert 160*F(257,256)==F(10280,64)
# Test both sides of the shifted endpoint, including the tie.
for sigma in (F(1,8), F(1,3), F(1,2), F(7,8)):
    for multiple in (F(1,2), F(1), F(3,2)):
        s = 3 + multiple*sigma/4
        old = min(max(s-1, 2*s-3), max(9-2*s, 5-s))
        new = min(max(s-1, 2*s-3-sigma), max(9-2*s, 5-s))
        assert 3 < s < 4 and old == 9-2*s
        assert old-new == max(0, sigma-4*(s-3))
# Check both strict core inequalities at all three depths.
depths = (F(1,2), F(1,5), F(1,16))
for depth in depths:
    assert F(8,1000) < depth/5 and F(11,10)*depth < F(3,4)
for before, after in zip(depths, depths[1:]):
    assert F(4,5)*before > F(11,10)*after

mesh=[F(i,4) for i in range(2,7)]
for i in range(32,97):
    x=F(i,64)
    vals={t:(t-1)**2+2*(t-1)*(x-t) for t in mesh}
    assert (max(vals.values())==vals[1]) == (F(7,8)<=x<=F(9,8))
    assert (x-1)**2-max(vals.values())==min((x-t)**2 for t in mesh)
assert (F(9,8)-1)**2==F(1,64)
for a,b,lo,hi in [(2,5,'0.40','0.22'),(5,16,'0.16','0.06875')]:
    assert F(4,5*a)==F(lo)>F(hi)==F(11,10*b)

def V(c):
    m,d=len(c),sum(c)
    value=sum(i*i for i in c)-Q(d*d,m)
    assert value==sum((i-Q(d,m))**2 for i in c)
    return value

def check_variance():
    cases=0
    for m in (1,2,3,4):
        for c in product(range(4),repeat=m):
            v=V(c)
            assert sum(V(c[:i]+(c[i]+1,)+c[i+1:]) for i in range(m))==m*v+m-1
            for shares in product(range(3),repeat=m):
                den=sum(shares)
                if not den: continue
                x=sum(Q(w,den)*(Q(sum(c),m)-cp) for cp,w in zip(c,shares))
                assert x*x<=v
                cases+=1
    print("prime-count variance and interval bound",cases)

check_variance()
