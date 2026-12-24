"""Exact finite checks for the comparison on the whole grid.

Run with Python 3.9 or later. Only the standard library is used.
The geometric conclusion is a contradiction. Accordingly the small arrays
test the actual maps and the sieve, and the numerical checks test the
strict bounds separately. No example assumes the contradiction.
"""
import math
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run without -O so that every assertion is checked.")

PRIMES = (2, 3)
# A or B at each cell is an integer diagonal matrix. Keep the diagonal.
WORDS = ((64, -8), (9, 5))
# g[w,p] in bits. At 2 the first matrix has an extra factor of 8.
G = {(0, 2): -2, (0, 3): 3, (1, 2): 3, (1, 3): 1}
BILL = {(0, 2): 1, (0, 3): 3, (1, 2): 3, (1, 3): 1}


def l1(x):
    return sum(map(abs, x))


def norm(x, p):
    if not x:
        return Q(0)
    z = Q(x)
    a, b = abs(z.numerator), z.denominator
    size = Q(1)
    while a % p == 0:
        size /= p
        a //= p
    while b % p == 0:
        size *= p
        b //= p
    return size


def fmax(xs, p):
    return max(norm(x, p) for x in xs)


def tensor(x, y):
    return tuple(a*b for a in x for b in y)


def add(rows):
    rows = tuple(rows)
    assert rows and all(len(x) == len(rows[0]) for x in rows)
    return tuple(map(sum, zip(*rows)))


def dot(x, y):
    y = tuple(y)
    assert len(x) == len(y)
    return sum(a*b for a, b in zip(x, y))


def split(w, p, gain=3):
    """Two rational diagonal terms, one with higher payment.

    Each term comes from a unit wire by scaling its first leg. Discard
    extra wires by selecting entry (0,0) to realize the stated payments.
    Denominators are allowed to be divisible by the other prime.
    """
    a = (8 if (w, p) == (0, 2) else 1) * Q(p**gain, 5-p)
    hi = (a, (-1 if w else 2)*a)
    lo = tuple(x-y for x, y in zip(WORDS[w], hi))
    result = ((lo, BILL[w, p]), (hi, BILL[w, p]+gain))
    assert add((lo, hi)) == WORDS[w]
    for term, fee in result:
        assert fmax(term, p) <= Q(2)**(G[w, p]-fee)
    assert norm(hi[0], 5-p) > 1
    return result


def chains(s, b):
    """Walk actual cell incidences. A cell (x,y) joins (x,y+1) to (x+1,y)."""
    n = s*b
    cells = set(product(range(n), repeat=2))
    paths = []
    for x, y in sorted(cells):
        if (x-1, y+1) in cells:
            continue
        path = []
        i, j = x, y
        while (i, j) in cells:
            path.append(i*n+j)
            i += 1
            j -= 1
        ends = ((x//b, (y+1)//b), (i//b, (j+1)//b))
        paths.append((tuple(path), ends))
    assert sorted(i for path, _ in paths for i in path) == list(range(n*n))
    return paths


def boundary():
    tested = 0
    for s, b in product(range(2, 9), range(1, 8)):
        paths = chains(s, b)
        keep = Counter(e for _, e in paths if e[0] != e[1])
        coarse = Counter(e for _, e in chains(s, 1))
        assert keep == Counter({e: b*c for e, c in coarse.items()})
        assert len(paths) - sum(keep.values()) == b-1
        full = Counter(e for _,e in paths)
        empty = ((0,0),(0,0))
        full[empty] += 1
        coarse[empty] += 1
        assert full == Counter({e:b*c for e,c in coarse.items()})
        assert sum(full.values()) == 2*s*b and full[empty] == b
        del coarse[empty]
        assert keep[((0, s), (s, 0))] == b
        # For one wire of length one, the price in a slice is the
        # number of fine subdivisions, including rounded end offsets.
        assert sum((z[0]-y[0])*c for (y, z), c in keep.items()) == b*s*s
        for a in range(2, 6):
            n, J, L = s*b, (s*b)**(a-1), s**(a-1)
            assert J == L*b**(a-1)
            assert sum(keep.values())*n**(a-2) == sum(coarse.values())*s**(a-2)*(J//L)
            assert b*s*n**(a-2) == J
            # A leg meets the boundary at a top face or another bottom face.
            hits = a*(n**a-(n-1)**a)
            assert hits <= a*a*J
            tested += 1
    print("Rounded chains and boundary counts:", tested)


def binary_map(s, b, mixed=False, free_loop=False):
    """Enumerate the nonzero columns on diagonal input support.

    The ordinary map contracts equal bits and projects a collapsed pair
    onto 00. On the 2 by 2 grid an alternative binary map replaces the
    center equality by an asymmetric row and lets the first endpoint
    duplicate a bit while the opposite endpoint forgets it.
    """
    paths = chains(s, b)
    live = [e for _, e in paths if e[0] != e[1]]
    # Order by coarse edge. The labels of identical copies are immaterial.
    paths.sort(key=lambda t: t[1])
    assert not mixed or (s, b) == (2, 1)
    rows = 4**len(live)
    columns = []
    for bits in product((0, 1), repeat=(s*b)**2):
        index = 0
        for h, (path, (left, right)) in enumerate(paths):
            x, y = bits[path[0]], bits[path[-1]]
            if mixed and len(path) == 2:
                if (x, y) == (0, 1):
                    break
            elif any(bits[i] != x for i in path):
                break
            if left == right:
                if x and not free_loop:
                    break
            else:
                index = 4*index + (0 if mixed and h == 0 else 2*x+y)
        else:
            dest = (index, index+rows//2) if mixed else (index,)
            assert len(set(dest)) == len(dest) and max(dest) < rows
            columns.append((bits, dest))
    return rows, columns


def image(matrix, words):
    rows, columns = matrix
    out = [0]*rows
    for bits, dest in columns:
        assert len(words) == len(bits)
        entry = math.prod(w[i] for w, i in zip(words, bits))
        for t in dest:
            out[t] += entry
    assert max(map(abs, out)) <= math.prod(map(l1, words))
    return tuple(out)


def full_wires(s,b):
    # Include the empty chain and both indices of every coincident pair.
    paths = chains(s,b)
    output = [0]*4**(len(paths)+1)
    for bits in product((0,1),repeat=(s*b)**2):
        if any(any(bits[i]!=bits[path[0]] for i in path) for path,_ in paths):
            continue
        coord = 0
        for path,_ in paths:
            coord = 4*coord+2*bits[path[0]]+bits[path[-1]]
        for empty in (0,1):
            output[4*coord+3*empty]+=1
    assert len(output)==4**(2*s*b) and sum(output)==2**(2*s*b)
    return tuple(output)


def wires():
    block=full_wires(2,1)
    assert full_wires(2,2)==tensor(block,block)
    # Additional checks on the local projection of same-site pairs.
    # Direct evaluation of 16 diagonal inputs, not a comparison of counts.
    pin = (1, 1)
    coarse = image(binary_map(2, 1), [pin]*4)
    fine = image(binary_map(2, 2), [pin]*16)
    expected = (1,)
    for _ in range(6):
        expected = tensor(expected, (1, 0, 0, 1))
    assert fine == expected == tensor(coarse, coarse)
    # Summing over a closed bit instead of fixing it doubles every entry.
    wrong = image(binary_map(2, 2, free_loop=True), [pin]*16)
    assert wrong == tuple(2*x for x in fine) and wrong != fine
    assert len(coarse) == 64 and l1(coarse) == 8
    # A binary matrix may copy its source into several coordinates.
    assert l1(image(binary_map(2, 1, mixed=True), [(1, 0)]*4)) == 2
    print("Full boundary", len(block)**2, "coordinates. Projection", len(fine), "nonzero", l1(fine))


def expand(matrix, tags, p):
    pieces = []
    g = sum(G[t, p] for t in tags)
    for terms in product(*(split(t, p) for t in tags)):
        vectors, fees = zip(*terms)
        y, cost = image(matrix, vectors), sum(fees)
        assert fmax(y, p) <= Q(2)**(g-cost)
        pieces.append((y, cost))
    assert add(y for y, _ in pieces) == image(matrix, [WORDS[t] for t in tags])
    return pieces


def minor(rows):
    if not rows:
        return 1
    return sum((-1)**j * x * minor([r[:j]+r[j+1:] for r in rows[1:]])
               for j, x in enumerate(rows[0]) if x)


def separating_form(kill, hit):
    """Small integer form vanishing on given rows but not on the last one."""
    support = [i for i, col in enumerate(zip(*kill, hit)) if any(col)]
    for cols in combinations(support, len(kill)+1):
        a = [tuple(row[i] for i in cols) for row in kill]
        w = [(-1)**j*minor([r[:j]+r[j+1:] for r in a]) for j in range(len(cols))]
        if not dot(w, (hit[i] for i in cols)):
            continue
        den = math.lcm(*(Q(t).denominator for t in w))
        coeff = [int(t*den) for t in w]
        common = math.gcd(*coeff)
        f = [0]*len(hit)
        for i, x in zip(cols, coeff):
            f[i] = x//common
        assert all(dot(f, row) == 0 for row in kill) and dot(f, hit)
        return tuple(f)
    raise AssertionError("The proposed rows do not separate")


def integer_tests():
    # For the two-site matrices X = diag(1,1) is an actual rational
    # local restriction of either word. Apply the inverse on the first leg.
    for w in WORDS:
        assert tuple(a*Q(1, a) for a in w) == (1, 1)
    # All independent choices of W, for two different binary maps.
    tested = 0
    for mixed in (False, True):
        matrix = binary_map(2, 1, mixed)
        for tags in product((0, 1), repeat=4):
            data = tuple(WORDS[t] for t in tags)
            block = image(matrix, data)
            assert all(isinstance(z, int) for z in block)
            assert l1(block) <= len(block)*math.prod(map(l1, data))
            for p in PRIMES:
                expand(matrix, tags, p)
                tested += 1

    # Two distinct integral blocks, one fixed form on their product.
    # Here k = r = ell = 1, N = J = L = 2. The small thresholds serve
    # only to test the filter. These blocks have no strict saving.
    matrix = binary_map(2, 1)
    orders = ((0, 1, 0, 1), (1, 0, 1, 0))
    blocks = [image(matrix, [WORDS[t] for t in tags]) for tags in orders]
    assert blocks[0] != blocks[1]
    before = tensor(*blocks)
    prices = {p: [expand(matrix, order, p) for order in orders] for p in PRIMES}
    low = [prices[p][0][0][0] for p in PRIMES]
    hit = prices[2][0][1][0]
    cancel = separating_form(low + blocks[:1], hit)
    detect = separating_form(low, blocks[0])
    second = (1,) + (0,)*(len(blocks[1])-1)
    assert blocks[1][0]
    def length(fee):
        return term_length(fee, 1, 2, 2, 2, 1, Q(9, 4), Q(1, 4))

    assert (length(8), length(9)) == (1, 2)
    for f in (cancel, detect):
        form = tensor(f, second)
        height = max(abs(x) for x in form).bit_length()
        z = dot(form, before)
        assert isinstance(z, int) and (z == 0) == (f == cancel)
        assert abs(z) <= 2**height*len(before)*math.prod(
            l1(WORDS[t]) for tags in orders for t in tags)
        for p in PRIMES:
            kept = 0
            discarded = []
            # Multilinearity evaluates a product exactly without storing
            # all 256 dense arrays of length 4096 at once.
            for (a, u), (b, v) in product(*prices[p]):
                value = dot(f, a)*dot(second, b)
                # At this scale L_Z=ceil((C_v(Z)+1)/9). Test the ceiling
                # exactly even at prime 3, without real logarithms.
                def exact_length(y,tags):
                    top=sum(G[t,p] for t in tags)+1
                    f=fmax(y,p)
                    assert f>0
                    ell=1
                    while Q(2)**(top-9*ell)>f:
                        ell+=1
                    assert Q(2)**(top-9*ell)<=f<Q(2)**(top-9*(ell-1))
                    return ell
                la,lb=exact_length(a,orders[0]),exact_length(b,orders[1])
                assert la>=length(u) and lb>=length(v)
                if la+lb <= 2:
                    assert value == 0 and u == v == 8
                    kept += 1
                else:
                    assert max(u, v) > 8 and u+v >= 19
                    assert norm(value, p) <= Q(2)**(
                        sum(G[t, p] for tags in orders for t in tags) - u - v)
                    discarded.append(value)
            assert kept == 1 and sum(discarded) == z
            assert norm(z, p) <= max(norm(u, p) for u in discarded)
            if p == 2:
                assert any(discarded)  # A zero value can involve genuine cancellation.
        if z:
            assert abs(z)*math.prod(norm(z, p) for p in PRIMES) >= 1

    # Changing the words across primes invalidates the product inequality.
    same = [image(matrix, (w,)*4)[0] for w in WORDS]
    assert same == [64**4, 9**4]
    ordinary = 2*64*max(l1(w)**4 for w in WORDS)
    assert all(abs(z)*norm(z, 2)*norm(z, 3) >= 1 for z in same)
    assert ordinary*norm(same[0], 2)*norm(same[1], 3) < 1
    # Repeating one prime also double counts its divisibility.
    assert 4*norm(4, 2)**2 < 1
    # Project to an actual integer multiple of a coordinate vector.
    chosen = same[0]
    basis = (0, 1, 0, 0)
    multiple = tuple(chosen*x for x in basis)
    assert fmax(multiple, 2) == norm(chosen, 2) < fmax(basis, 2)
    for f in product(range(-2, 3), repeat=4):
        assert (dot(f, multiple) == 0) == (dot(f, basis) == 0)
    # A single height-one test need not stay valid at doubled length.
    x, y = (1, 0), (1, 4)
    assert all(dot(f, y) or not dot(f, x) for f in product(range(-2, 3), repeat=2))
    form = tensor((4, -1), (1, 0))
    assert max(map(abs, form)) == 4
    assert dot(form, tensor(y, y)) == 0 and dot(form, tensor(x, x)) != 0
    print("Integer grid expansions:", tested, "two-block tests with", len(before), "entries")


def word_blocks():
    """Expand the entire group at a cell, including odd multiplicities."""
    order = (0, 1, 1, 0, 1, 1, 0, 1)
    assert all(order.count(t) % 2 for t in (0, 1))
    grouped = []
    for p in PRIMES:
        main=[i for w in (0,1) for i,t in enumerate(order) if t==w]
        assert sorted(main)==list(range(len(order)))
        pieces, payments = {}, {}
        for choice in product((0, 1), repeat=len(main)):
            high = tuple(sum(h for h, i in zip(choice, main) if order[i] == w)
                         for w in (0, 1))
            # Restore the original order before multiplying the coordinates.
            slots = [WORDS[t] for t in order]
            fee = 0
            for h, i in zip(choice, main):
                slots[i], amount = split(order[i], p)[h]
                fee += amount
            row = (1,)
            for slot in slots:
                row = tensor(row, slot)
            assert payments.setdefault(high, fee) == fee
            pieces[high] = add((pieces[high], row)) if high in pieces else row
        expected = (1,)
        for t in order:
            expected = tensor(expected, WORDS[t])
        assert add(pieces.values()) == expected
        assert len(pieces) == (3+1)*(5+1) < 2**len(main)
        money = sum(G[t, p] for t in order)
        for high, row in pieces.items():
            assert fmax(row, p) <= Q(2)**(money-payments[high])
        grouped.append(len(pieces))
    print("Full batches at 2 and 3:", grouped)


def scale_test():
    rows = zero = reference = 0
    for a, s, q in product(range(2, 6), (2, 3, 10), (Q(1, 3), Q(17, 2), Q(9), Q(11))):
        cnt, L, sigma = a*(a-1)//2, s**(a-1), Q(1, s*s)
        for wire in ([Q(2)]*cnt, [Q(17+3*i, 7) for i in range(cnt)],
                     [1+Q(i+1, 4*s*s*cnt) for i in range(cnt)]):
            t = wire+[Q(0), Q(2, 3), Q(5), Q(0)]
            u = [x+sigma for x in t]
            assert all(y > 0 and x <= y <= x+sigma for x, y in zip(t, u))
            r = math.lcm(*((q*L/y).denominator for y in u))
            powers = [int(r*q*L/y) for y in u]
            assert all(j >= 1 and j*y == r*q*L for j, y in zip(powers, u))
            reference += 1
            d = q+1
            assert max(j*x for j, x in zip(powers, t)) <= r*q*L < r*d*L
            for i, factor, shift in product(range(len(t)), (0, Q(1, 17), 1, Q(17, 13)),
                                             (0, Q(1, 3), 1, Q(5, 4))):
                prices = [factor*y for y in u]
                prices[i] *= shift
                alpha = max(x/y for x, y in zip(prices, u))
                pv = max(j*x for j, x in zip(powers, prices))
                assert pv == r*q*L*alpha
                if not alpha:
                    assert pv == 0 and all(x == 0 for x in prices)
                    zero += 1
                # At a coarse cell t_i = c_i/s. The long step crosses one boundary. Division by b
                # gives the bound N times the fine price <= alpha(c_i+1/s).
                assert all(s*x <= alpha*(s*y+Q(1, s)) for x, y in zip(prices, t))
                rows += 1
    print("Upper scale:", reference, "lists,", rows, "rows,", zero, "at zero scale")


def term_length(xi, k, N, J, L, r, q, delta):
    return math.ceil((Q(xi, N)+k*J*delta)/(r*L*q))


def lengths():
    stats = Counter()
    q, delta = Q(7), Q(1, 2)
    for a, s, b, r, k, e in product(range(2, 6), (2, 3, 10), (1, 2, 5),
                                    (1, 3, 8), (17, 31), (1, 3)):
        N, L = s*b, s**(a-1)
        J, h = N**(a-1), r
        ell = k*h*J//(r*L)
        assert k*h*J == ell*r*L and r*L*q < k*h*J*delta
        assert J % L == 0 and k <= ell
        assert Q(k, 8*e) + Q(ell, 8*e) <= Q(ell, 4*e)
        costs = []
        for offset in (-1, Q(-1, 3), 0, Q(1, 7), Q(1, 2), 1, Q(6, 5)):
            xi = N*((ell+offset)*r*L*q-k*h*J*delta)
            length = term_length(xi, k*h, N, J, L, r, q, delta)
            assert length == ell + math.ceil(offset) > 0
            assert (length-1)*r*L*q < xi/N + k*h*J*delta <= length*r*L*q
            costs.append((xi, length))
        for (x, t), (y, u) in product(costs, repeat=2):
            stats['pairs'] += 1
            if t+u <= 2*ell:
                padding = 2*ell-t-u
                assert padding >= 0 and padding+t+u == 2*ell
                stats['padded'] += padding > 0
                stats['one-long'] += max(t, u) > ell
            else:
                stats['discarded'] += 1
                assert x+y > 2*k*h*N*J*(q-2*delta)
                # Rounding the sum instead of each factor can change the decision.
                stats['wrong-rounding'] += math.ceil(
                    ((x+y)/N + 2*k*h*J*delta)/(r*L*q)) <= 2*ell
    assert all(stats.values())
    print("Supply lengths:", dict(stats))


def ceil_log2(n):
    assert isinstance(n, int) and n > 0
    return (n-1).bit_length()


def concrete_budget():
    """All strict margins at once. The logarithms are bounded by integers.

    Here regard the same two integer columns as vectors supported at one
    site. Their rational terms can be made at that site with a scalar
    letter for each stated fee. Only the price and norm data are tested.
    A product of these vectors cannot supply X across the two sites.
    """
    d, q, delta, lam = 10, Q(79, 8), Q(1, 4), 1
    a,H,b,w0,gain = 2,1024,32,1,12
    D,eta,M = 15,4,1
    s = H*H
    L, N = s**(a-1), s*b
    J = N**(a-1)
    m = len(set(PRIMES))
    gamma=q-3*delta
    assert m == len(PRIMES) and 0<delta<min(1,Q(d,4),Q(eta,12*M))
    assert d-delta<q<d and gamma>0
    eps=Q(1,s)+Q(2*w0*D,H)
    movement=Q(4*M*D,H)
    assert movement < delta and d-gamma+movement+6*M*delta<eta
    # A split term uses one scalar at the declared price. Its charge
    # depends only on the letter, the prime and the choice of term.
    assert eps<=delta/2 and lam<=b*delta/2
    fees={0,1,d}
    for t, w in enumerate(WORDS):
        assert lam*ceil_log2(l1(w))+sum(G[t,p]+eps for p in PRIMES)<m*gamma
        fees.update(fee for p in PRIMES for _,fee in split(t,p,gain))
    bounds=[Q(x,s)+Q(1,s*s) for x in fees]
    r=math.lcm(*((q*L/u).denominator for u in bounds))
    assert all((r*L*q/u).denominator==1 for u in bounds)
    # Count two indices on all 2s end pairs, including the empty chain.
    log_format = 4*s
    c = r*(L*N*delta - log_format - 1)
    assert c.denominator == 1 and c>0
    c=int(c)
    assert L*(N-s)*delta <= lam*(Q(c,r)+log_format)<L*N*delta
    k,e,h=gain*2**72,3,r
    ell=k*h*J//(r*L)
    total=k*h*N*J
    assert J%L==0 and k*h*J==ell*r*L and r*L*q<k*h*J*delta
    assert c*(h*J//(r*L))*k == c*ell
    P=(k*h+1)**2
    assert 8*e*(ceil_log2(m)+N*J*ceil_log2(P)) <= ell
    assert lam*(c*ell+r*ell*log_format)==total*(delta-Q(1,L*N))
    # Candidate values of C_v(Z) at the strict cutoff, with one
    # short input per letter. The two types have mean base fee 2.
    base=(2+eps)*total
    cut=((q-delta)*total-base)/gain
    assert cut.denominator==1 and 0<cut<total
    cut=int(cut)
    samples = []
    for high in (0, cut-1, cut, cut+1, total):
        xi = base + gain*high
        length = term_length(xi, k*h, N, J, L, r, q, delta)
        assert Q(xi, N)+k*h*J*movement <= length*r*L*q
        samples.append((xi, length))
    assert samples[0][1] < ell and samples[2][1] == ell
    assert samples[3][1] == ell+1
    assert Q(samples[2][0], N)+k*h*J*delta == ell*r*L*q

    for j in (1, 2, 3):
        assert Q(j*k, 8*e)+ceil_log2(m)+j*N*J*ceil_log2(P) <= Q(j*ell, 4*e)
        worst = {}
        for p in PRIMES:
            g = j*(total//2)*(G[0, p]+G[1, p]+2*eps)
            for factors in product(samples, repeat=j):
                xi = sum(x for x, _ in factors)
                used = sum(t for _, t in factors)
                if used <= j*ell:
                    continue
                assert j*k*h*J*q < used*r*L*q <= Q(xi, N)+j*k*h*J*delta+j*r*L*q
                assert xi > j*total*(q-2*delta)
                local = g-xi
                assert local < g-j*total*(q-2*delta)
                worst[p] = max(worst.get(p, local), local)
        assert set(worst) == set(PRIMES)
        ordinary = lam*j*((total//2)*sum(ceil_log2(l1(w)) for w in WORDS)
                          + c*ell + r*ell*log_format)
        # Use each prime's own worst-case discarded product.
        assert ordinary+sum(worst.values()) < (1-m)*j*total*delta < 0
    print("Strict budget: s =", s, "b =", b, "N =", N, "J =", J, "L =", L,
          "r bits =", r.bit_length(), "ell =", ell, "movement =", movement,
          "delta =", delta, "j = 1,2,3")

if __name__ == "__main__":
    boundary()
    wires()
    integer_tests()
    word_blocks()
    scale_test()
    lengths()
    concrete_budget()
