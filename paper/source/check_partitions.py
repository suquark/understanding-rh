"""Two integer factorizations of the product of identity matrices.
The block order A,B,X,Y denotes A,B,C,D. The script uses e for the first
degree cap H and h for the second cap E. It also tests smaller variable sets."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from collections import defaultdict
from itertools import product
from math import comb, prod

# Counts of all partitions of weight <= M, computed by multiplicity.
counts = [1]+[0]*400
for part in range(1,len(counts)):
    for j in range(part,len(counts)):
        counts[j] += counts[j-part]
for j in range(1,len(counts)):
    counts[j] += counts[j-1]
assert counts[:4] == [1,2,4,7]


def add(out, poly, scalar=1):
    for m, c in poly.items():
        out[m] = out.get(m, 0) + scalar * c
        if not out[m]:
            del out[m]
    return out


def polynomials(n, e, h):
    """Compute P and the two cut expansions independently."""
    blocks = [slice(1 + i*n, 1 + (i+1)*n) for i in range(4)]
    caps = (e, e, h, h)
    one = {(0,) * (1+4*n): 1}

    def var(i):
        return {tuple(int(j == i) for j in range(1+4*n)): 1}

    z = var(0)
    A, B, X, Y = [[var(i) for i in range(s.start, s.stop)] for s in blocks]

    def mul(p, q):
        out = defaultdict(int)
        for a, u in p.items():
            for b, v in q.items():
                m = tuple(x + y for x, y in zip(a, b))
                if all(sum(m[s]) <= c for s, c in zip(blocks, caps)):
                    out[m] += u*v
        return {m: c for m, c in out.items() if c}

    def times(polys):
        out = one
        for p in polys:
            out = mul(out, p)
        return out

    def sub(p, q):
        return add(p.copy(), q, -1)

    def factor(kind, a, b):
        ab = times((z, a, b))
        if kind == 'K':
            return sub(one, ab)
        linear = add(a.copy(), b)
        return add(sub(one, linear if kind == 'L' else mul(z, linear)), ab)

    def factors(kind, left, right):
        return (factor(kind, a, b) for a in left for b in right)

    direct = times(f for k, u, v in [('K', A, B), ('K', X, Y), ('L', A, X),
                                     ('L', B, Y), ('R', A, Y), ('R', B, X)]
                   for f in factors(k, u, v))

    def cut(x, y, swapped):
        # First use A,x on the left and B,y on the right. Interchange
        # x,y for the second calculation, preserving the variable names.
        def entries(u, v):
            return [(one, a) for a in u] + [(sub(one, mul(z, b)), sub(one, b)) for b in v]

        left, right = entries(A, x), entries(B, y)
        m = 2*n
        f = [{} for _ in range(m+1)]
        for bits in product((0, 1), repeat=m):
            i = sum(bits)
            add(f[i], times(row[b] for row, b in zip(left, bits)), (-1)**i)
        col = [[times([r]*(m-i) + [s]*i) for i in range(m+1)] for r, s in right]
        right_sums = defaultdict(dict)
        for degrees in product(range(m+1), repeat=m):
            # Only the first n columns are (1,b_j). The other n
            # columns have terms independent of their outside variable.
            if sum(degrees[:n]) > e:
                continue
            rho = tuple(sorted((i for i in degrees if i), reverse=True))
            add(right_sums[rho], times(c[i] for c, i in zip(col, degrees)))

        groups, result = {}, {}
        L, R = times(factors('L', A, x)), times(factors('L', B, y))
        for rho, v in right_sums.items():
            u = times([L] + [f[i] for i in rho] + [f[0]]*(m-len(rho)))
            v = mul(R, v)
            # Left and right really use disjoint blocks, even after the swap.
            assert all(sum(t[s]) == 0 for t in u for s in (blocks[1], blocks[2 if swapped else 3]))
            assert all(sum(t[s]) == 0 for t in v for s in (blocks[0], blocks[3 if swapped else 2]))
            groups[rho] = u, v
            term = times([z]*sum(rho) + [u, v])
            add(result, term)
        return groups, result

    first, q = cut(X, Y, False)
    second, q_swap = cut(Y, X, True)
    scalar = times([sub(one, z)]*(n*n))
    assert all(k <= sum(a) for k, *a in direct)
    mirror = {(sum(a)-k, *a): c for (k, *a), c in direct.items()}
    assert q == mul(scalar, direct)
    assert q_swap == mul(scalar, mirror)
    return direct, first, second


def prefix(groups, n, N, bound, swap):
    """One product per (partition, left power) at the *fixed* cutoff bound.
    On the second cut the outside degrees separately determine the two
    shifts N-l and N+1-l'. The right factor sums by coefficient extraction.
    """
    out = defaultdict(int)
    used = set()
    for rho, (u, v) in groups.items():
        if sum(rho) > bound:
            continue
        left = defaultdict(dict)
        for (i, *a), val in u.items():
            j = i + (N-sum(a) if swap else 0)
            assert j >= 0
            if j <= bound:
                left[j][tuple(a)] = val
        for j, p in left.items():
            right = defaultdict(int)
            for (i, *b), val in v.items():
                t = i + (N+1-sum(b) if swap else 0)
                assert t >= 0
                e = bound-sum(rho)-j-t
                if e >= 0:
                    right[tuple(b)] += val * comb(n*n+e, e)
            if p and any(right.values()):
                used.add((rho, j))
            for a, x in p.items():
                for b, y in right.items():
                    out[tuple(s+t for s, t in zip(a, b))] += x*y
    assert len(used) <= (bound+1)*counts[bound]
    return {m: v for m, v in out.items() if v}


def readers(n, cap):
    """Derive the triangular matrix directly from binary matrices."""
    signed = defaultdict(int)
    for cells in product((0, 1), repeat=n*n):
        rows = tuple(sum(cells[i*n:(i+1)*n]) for i in range(n))
        cols = tuple(sum(cells[j::n]) for j in range(n))
        signed[rows, cols] += (-1)**sum(cells)

    exps = [a for a in product(range(cap+1), repeat=n) if sum(a) <= cap]
    parts = [a for a in exps if a == tuple(sorted(a, reverse=True))]
    conjugates = [tuple(sum(v >= j for v in a) for j in range(1, n+1)) for a in parts]

    def undo(row):
        # Coefficients of the inverse of the extra unary factor.
        return {a: prod(comb(2*n + k-i - 1, k-i) for i, k in zip(a, row))
                for a in exps if all(i <= k for i, k in zip(a, row))}

    left, right = [], [undo(a) for a in parts]
    for i, a in enumerate(conjugates):
        assert all(signed[a, b] == 0 for b in parts[i+1:])
        sign = signed[a, parts[i]]
        assert sign == (-1)**sum(a)
        row = undo(a)
        for j in range(i):
            add(row, left[j], -signed[a, parts[j]])
        left.append({m: sign*c for m, c in row.items()})
    return left, right


def project(poly, maps, n):
    """Apply four integer linear maps without mixing different legs."""
    out = defaultdict(int)
    for a, c in poly.items():
        entries = [rows.get(a[i*n:(i+1)*n], ()) for i, rows in enumerate(maps)]
        for picks in product(*entries):
            out[tuple(i for i, _ in picks)] += c * prod(w for _, w in picks)
    return {m: c for m, c in out.items() if c}


def check(n, e, h):
    direct, first, second = polynomials(n, e, h)
    L, R = readers(n, e)
    U, V = readers(n, h)
    maps = []
    for rows in (L, R, U, V):
        inv = defaultdict(list)
        for i, row in enumerate(rows):
            for a, c in row.items():
                inv[a].append((i, c))
        maps.append(inv)
    target = {(i, i, j, j): 1 for i in range(len(L)) for j in range(len(U))}
    for b in range(2*(e+h)+1):
        low = prefix(first, n, e+h, b, False)
        high = prefix(second, n, e+h, 2*(e+h)-b, True)
        expected = [{}, {}]
        for (k, *a), c in direct.items():
            add(expected[k > b], {tuple(a): c})
        assert (low, high) == tuple(expected), (n, e, h, b)
        assert add(project(low, maps, n), project(high, maps, n)) == target, (n, e, h, b)
    print(f'N={n}, E={e}, H={h}: {len(direct)} nonzero coefficients, '
          f'{2*(e+h)+1} threshold(s), I_{len(L)} x I_{len(U)}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable exact comparisons.')
    for case in [(0, 0, 0), (1, 0, 0), (1, 1, 1), (2, 1, 2), (2, 2, 1), (2, 2, 2), (3, 2, 1)]:
        check(*case)
    # A coefficient before any linear map. The two lists use 1 and 3 as cutoffs.
    p, u, v = polynomials(2, 1, 1)
    m = (1,0,0,0,1,0,0,0)
    assert [p.get((k,*m),0) for k in range(6)] == [3,9,4,0,0,0]
    assert prefix(u,2,2,1,False)[m] == 12 and prefix(v,2,2,3,True)[m] == 4
    # Count the 3 by 3 matrices in the displayed block, without the sign.
    block = defaultdict(int)
    for bits in product(range(2), repeat=9):
        if sum(bits) == 3:
            rows = tuple(sum(bits[j:j+3]) for j in (0,3,6))
            cols = tuple(sum(bits[j::3]) for j in range(3))
            block[rows,cols] += 1
    rows = [(3,0,0), (2,1,0), (1,1,1)]
    assert [[block[u,v] for v in reversed(rows)] for u in rows] == [[1,0,0],[3,1,0],[6,3,1]]
    for r in range(1,21):
        assert 2**r <= counts[r*r] <= 2**(6*r)
        for k in range(1,20//r+1):
            assert counts[r*r]**k <= counts[(k*r)**2]
    print("Weight-three matrix, two shifted sums, and integer partition bounds through 400 passed.")

    # The cumulative recurrence computes the cumulative counts directly. Compare
    # against the independent exact-weight table followed by prefix sums.
    row = [1]*401
    for part in range(1,len(row)):
        for j in range(part,len(row)):
            row[j] += row[j-part]
    assert row == counts
    print("Cumulative recurrence agrees at all 401 cutoffs.")

    # Both test matrices use AC rows and BD columns.
    p, u, v=polynomials(2,1,1)
    L,R=readers(2,1)
    maps=[]
    for rows in (L,R,L,R):
        inv=defaultdict(list)
        for i,row in enumerate(rows):
            for a,c in row.items():inv[a].append((i,c))
        maps.append(inv)
    series=[project({a[1:]:c for a,c in p.items() if a[0]==k},maps,2) for k in range(5)]
    assert [s.get((1,1,1,0),0) for s in series]==[6,-20,20,-6,0]
    assert [s.get((1,1,1,1),0) for s in series]==[9,-42,67,-42,9]
    mat=lambda t:[[t.get((i,j,a,b),0) for j,b in product((0,1),repeat=2)] for i,a in product((0,1),repeat=2)]
    assert mat(project(prefix(u,2,2,2,False),maps,2))==[[1,0,0,0],[0,1,0,-6],[0,0,1,-6],[0,6,6,34]]
    assert mat(project(prefix(v,2,2,2,True),maps,2))==[[0,0,0,0],[0,0,0,6],[0,0,0,6],[0,-6,-6,-33]]
    def works(a,b,c,d,r):
        s=a*a+b*b
        plus=min(c*c,max(s,2*s-d*d))
        minus=2*s-plus
        assert 0<=plus<=c*c and 0<=minus<=d*d
        jobs=[(a,a*a,0),(b,b*b,0),(c,plus,plus),(d,minus,minus)]
        return all(counts[m*r*r]*(e*r*r+1)<=counts[r*r]**(k+1) for k,m,e in jobs)
    assert works(1,1,3,3,1)
    assert not works(1,1,2,2,1) and works(1,1,2,2,2)
    assert counts[4]==12 and counts[8]*9==603
    for a,b,c,d in product(range(1,6),repeat=4):
        if c*c+d*d>=2*(a*a+b*b):
            for r in range(1,5):works(a,b,c,d,r)
    print("Checked two 4x4 matrices, coefficient polynomials, and four size tests.")
    # Apply a fixed restriction that mixes all slots after grouping.
    for m,n in product(range(1,4),repeat=2):
        for j in range(1, m*n+1):
            E,Z=(1,-2),(3,5)
            by_count=[0]*(j+1)
            for word in product([0,1],repeat=j):
                i=sum(word)
                assert i*m-(j*n)==sum(m*bit-n for bit in word)
                by_count[i]+=prod((Z if bit else E)[l%2] for l,bit in enumerate(word))
            assert sum(by_count)==prod(E[l%2]+Z[l%2] for l in range(j))
        def apply(w):
            return sum((1+sum(xs)) * prod((Z if d else E)[x] for d,x in zip(w,xs))
                       for xs in product((0,1),repeat=m))
        table={w:apply(w) for w in product([0,1],repeat=m)}
        by_count=[0]*(m*n+1)
        for w in product([0,1],repeat=m*n):
            by_count[sum(w)]+=prod(table[w[i:i+m]] for i in range(0,m*n,m))
        assert sum(by_count)==sum(table.values())**n
    print("Checked grouped coefficients before and after a fixed linear map.")
