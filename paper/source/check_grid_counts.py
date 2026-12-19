"""Integer and rational coefficient identities for the height comparison."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from itertools import product
from math import comb, prod

def coefficient(j, TZE):
    """One entry of a tensor power as a polynomial in z, before any map."""
    coeff=[F(1)]
    for t,z in TZE:
        nxt=[F(0)]*(len(coeff)+1)
        for k,c in enumerate(coeff):
            nxt[k]+=c*(t-z)
            nxt[k+1]+=c*z
        coeff=nxt
    assert len(coeff)==j+1
    return coeff

def subsets(j,TZE):
    coeff=[F(0)]*(j+1)
    for mask in product((0,1),repeat=j):
        r=sum(mask)
        v=prod(values[keep] for values,keep in zip(TZE,mask))
        for i in range(r+1):
            coeff[i]+=v*((-1)**(r-i))*comb(r,i)
    return coeff

def test_coefficient():
    examples=((F(0),F(1)),(F(-1),F(1)),(F(3,2),F(-2,3)),(F(2),F(0)))
    checked=0
    for j in range(6):
        for inputs in product(examples,repeat=j):
            q=coefficient(j,inputs)
            assert subsets(j,inputs)==q
            assert sum(q)==prod(t for t,z in inputs)
            checked+=len(q)
    print(f"{checked} coefficient identities checked, j=0,...,5, including signed, zero and rational entries.")

test_coefficient()

def combine(total,rem,a):
    result=0
    for word in product(range(2),repeat=len(total)):
        m=a[sum(word)]
        for i,x in enumerate(word):
            m*=rem[i] if x else total[i]-rem[i]
        result+=m
    return result
for n in range(1,9):
    T=[i*i-3 for i in range(n)]
    Z=[2-i for i in range(n)]
    for r in range(n+1):
        for a in [[int(i==r) for i in range(n+1)],[0 if i<r else (-1)**i*(i+2) for i in range(n+1)]]:
            diff=[y-x for x,y in zip(a,a[1:])]
            assert not any(diff[:max(0,r-1)])
            assert combine(T,Z,a)==T[0]*combine(T[1:],Z[1:],a)+Z[0]*combine(T[1:],Z[1:],diff)
print('First difference, coefficient extraction and non-unit sequences')

# A single tile has two parties with a two-valued index at each end.
E = ((-2, 1), (3, 0))
Z = ((0, -1), (1, 2))
tested = 0
for j in range(1, 6):
    words = list(product((0, 1), repeat=j))
    for r in words:
        for c in words:
            # Independent expansion at a fixed output entry.
            coeffs = [1]
            for x, y in zip(r, c):
                v = [0] * (len(coeffs)+1)
                for i, a in enumerate(coeffs):
                    v[i] += a*E[x][y]
                    v[i+1] += a*Z[x][y]
                coeffs = v
            # For each shared string the two parties permute their
            # coordinates separately, each using only its own index.
            via_maps = [0]*(j+1)
            for w in words:
                i = sum(w)
                order = sorted(range(j),key=lambda k: -w[k])
                x = [r[k] for k in order]
                y = [c[k] for k in order]
                via_maps[i] += prod((Z if k<i else E)[x[k]][y[k]] for k in range(j))
            assert via_maps == coeffs
            assert sum(via_maps) == prod(E[x][y]+Z[x][y] for x,y in zip(r,c))
            tested += j+1
    for i in range(j+1):
        assert sum(sum(w)==i for w in words) == comb(j,i)
        for l in range(1,6):
            for h in range(l+1):
                for a, b in [(1,7),(2,5),(3,4)]:
                    assert (b*i-a*j)+(b*h-a*l) == b*(i+h)-a*(j+l)
print(f"{tested} coefficient entries from local permutations checked, including both endpoint counts.")

# Signed digits. Greedy choices use the slices at the current site and
# may be reversed together to reduce the integer row after division by two.
def l1(row):
    return sum(map(abs,row))

def expand_row(original, slices, weights):
    def squared(u):
        return sum(w*x*x for w,x in zip(weights,u))
    q = original
    digits = []
    quotients = []
    while any(q):
        d = []
        u = (0,)*len(weights)
        for value,x in zip(q,slices):
            if value%2 == 0:
                d.append(0)
                continue
            a = tuple(s+t for s,t in zip(u,x))
            b = tuple(s-t for s,t in zip(u,x))
            assert squared(a)+squared(b)==2*(squared(u)+squared(x))
            if squared(a)<=squared(b):
                d.append(1)
                u = a
            else:
                d.append(-1)
                u = b
        if l1([v-z for v,z in zip(q,d)])>l1(q):
            d = [-z for z in d]
        action = tuple(sum(z*x[i] for z,x in zip(d,slices)) for i in range(len(weights)))
        assert squared(action) <= sum(map(squared,slices))
        assert all((v-z)%2==0 for v,z in zip(q,d))
        nxt = tuple((v-z)//2 for v,z in zip(q,d))
        assert 2*l1(nxt)<=l1(q)
        q = nxt
        digits.append(tuple(d))
        quotients.append(q)
    assert len(digits) <= l1(original).bit_length()
    assert tuple(sum(d[j]<<i for i,d in enumerate(digits)) for j in range(len(original))) == original
    return digits,quotients

assert expand_row((5,3),[(1,),(1,)],(1,)) == ([(1,-1),(0,0),(1,-1),(0,1)],
                                                   [(2,2),(1,1),(0,1),(0,0)])
nrows = 0
for row in product(range(-5,6),repeat=3):
    for weights in [(1,1),(2,0),(0,0),(1,3)]:
        expand_row(row,[(1,2),(1,0),(-2,3)],weights)
        nrows += 1
print(f"Signed digits reconstructed {nrows} rows with ties, zeros and negative entries.")
