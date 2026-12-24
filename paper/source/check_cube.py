"""Exact finite tests for the shared table of offsets and independent list orders.

A cell x lies in C_t, a vertex y in B_t. Keep occurrences distinct even
when v(y) is repeated. Small grids check the identities. The final checks
select large parameters by integer and rational comparisons alone.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, factorial, isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def add(y, i, delta=1):
    return y[:i]+(y[i]+delta,)+y[i+1:]


def grid(m, n):
    return list(product(range(n), repeat=m))


def location(y, v):
    return tuple(sum(a*u[k] for a, u in zip(y, v)) for k in (0, 1))


def coord_sum(prices, points, axis):
    return sum(n * points[p][axis] for p, n in prices.items())


def paths(cells, t, i, j, stats):
    """Join x+e_j to x+e_i. Independently generate the claimed end pairs."""
    a = len(cells[0])
    assert i != j
    pairs = Counter()
    visited = set()
    chains = []
    for x in cells:
        if x[i] and x[j] < t-1:
            continue
        y = add(x, j)
        start = y
        chain = []
        while y[i] < t and y[j] > 0:
            z = add(y, j, -1)
            assert z not in visited
            visited.add(z)
            chain.append(z)
            y = add(z, i)
        assert (start[i] == 0 or start[j] == t) and (y[i] == t or y[j] == 0)
        assert y[i]-start[i] == start[j]-y[j] == len(chain)
        chains.append((start,y,chain))
        pairs[start,y,len(chain)] += 1
    assert visited == set(cells)
    expected = Counter()
    for a0 in cells:
        if a0[i] or a0[j]:
            continue
        for u in range(t):
            if u:
                expected[add(a0,j,u), add(a0,i,u), u] += 1
            expected[add(add(a0,i,u),j,t), add(add(a0,i,t),j,u), t-u] += 1
    assert pairs == expected
    assert len(chains) == (2*t-1)*t**(a-2) <= 2*t**(a-1)
    assert sum(len(c) for _,_,c in chains) == t**a
    stats["directed paths"] += len(chains)
    return chains


def move(u, v, t):
    """Distance fraction t on a tripod. The common origin has name (0,0)."""
    i,x = u
    j,y = v
    if i == j:
        return i, (1-t)*x+t*y
    z = (1-t)*x-t*y
    return (i if z > 0 else j if z < 0 else 0), abs(z)


def distance(u, v):
    return abs(u[1]-v[1]) if u[0] == v[0] else u[1]+v[1]


def mean(xs):
    value = xs[0]
    for j,y in enumerate(xs[1:], 2):
        step = move(value,y,F(1,j))
        assert j*distance(value,step) == distance(value,y)
        value = step
    return value


def compose(g, r):
    return tuple(g[k] for k in r)


def independent_orders(stats):
    """The same columns must work for every pair of orders in one round."""
    A,B,C = ((i,F(1)) for i in range(3))
    for lists in (((A,), (B,)), ((A,B), (B,A), (C,C)),
                  ((A,B,C), (A,C,B), (A,A,C), (B,B,B))):
        length = len(lists[0])
        orders = tuple(permutations(range(length)))
        n = factorial(length)
        assert len(orders) == n
        columns = [{g:L[g[0]] for g in orders} for L in lists]
        # Test different permutations of the very same list as well.
        orders_at = [(i,p) for i in range(len(lists)) for p in orders]
        def value(row,ix,g):
            return row[ix[0]][compose(ix[1],g)]
        def bill(row,x,y):
            return sum(distance(value(row,x,g),value(row,y,g)) for g in orders)/n
        tests = list(combinations(orders_at,2))
        for x,y in tests:
            paired = [(lists[x[0]][x[1][k]],lists[y[0]][y[1][k]]) for k in range(length)]
            assert bill(columns,x,y) == sum(distance(u,v) for u,v in paired)/length
        if length == 3:
            # Let g be the identity and let pi swap the last two labels.
            # The initial paired list is (A,A), (B,B), (C,C).
            # Left multiplication reads the second column in the wrong order.
            pi = (0,2,1)
            assert bill(columns,(0,orders[0]),(1,pi)) == 0
            left = mean([columns[0][r] for r in orders])
            right = mean([columns[1][compose(pi,r)] for r in orders])
            wrong = mean([columns[1][compose(r,pi)] for r in orders])
            assert left == right == (2,F(1,3))
            assert wrong == (1,F(1,3)) and distance(left,wrong) == F(2,3)
            stats["wrong order caught"] += 1
        def diameter(col):
            return max(distance(x,y) for x in col.values() for y in col.values())
        # Continue to a fixed tolerance, without enumerating formal price rows.
        for _ in range(32):
            new = [{g:mean([col[compose(g,r)] for r in orders]) for g in orders}
                   for col in columns]
            for col,nxt in zip(columns,new):
                pairs = sum(distance(u,v) for u in col.values() for v in col.values())
                assert diameter(nxt) <= pairs/(n*n) <= F(n-1,n)*diameter(col)
                if len(set(col.values())) == 1:
                    assert nxt == col
            for x,y in tests:
                old = bill(columns,x,y)
                for g in orders:
                    for ix in (x,y):
                        assert all(compose(compose(ix[1],g),r) == compose(ix[1],compose(g,r))
                                   for r in orders)
                    assert distance(value(new,x,g),value(new,y,g)) <= old
                    stats["independent order inequalities"] += 1
            columns = new
            if 2*max(map(diameter,columns)) <= F(1,128):
                break
        else:
            raise AssertionError("The example failed to shrink")
        for x,y in tests:
            u,v = columns[x[0]][orders[0]],columns[y[0]][orders[0]]
            assert distance(u,v) <= bill(columns,x,y)+F(1,128)


def first_grid(a,H,b,stats):
    """In the unrounded placement match internal vertices for wires, with one common
    order for all legs of a translated array. Coordinates are on a line."""
    K,B = H*H*b,H*b
    assert K+B+b<=2*K
    cells = grid(a,K)
    aux = grid(a,B)
    # Positions are distinct. Different vertices at the same position
    # have to contribute with all their multiplicities.
    v = tuple(F(i,2) for i in range(a))
    lam,M = F(3),F(4)
    D = sum(max(1,ceil(abs(x)))+lam+1 for x in v)
    def site(y):
        return sum(c*d for c,d in zip(y,v))
    positions = {y:site(y) for y in grid(a,K+B+1)}
    assert len(set(positions.values())) < len(positions)
    samples = tuple(positions[z] for z in aux)
    assert len(set(samples)) < len(samples)
    offsets = sum(samples)/len(samples)
    # These are perturbed numerical positions used to test the inequalities.
    # No price at an abstract average is identified with a Euclidean mean.
    g = {y:positions[y]+offsets+F((-1)**y[0],16) for y in grid(a,K+1)}
    assert all(abs(g[y]-positions[y]) <= B*D for y in g)
    for x,z in product(cells,aux):
        w = tuple(u+h for u,h in zip(x,z))
        assert max(w) < K+B
        assert all(positions[add(w,i)] == positions[x]+positions[z]+v[i] for i in range(a))
        stats["simultaneous translations"] += 1
    pairs = list(combinations(range(a),2))
    delta = F(1,16)
    ds = []
    whole,upper = [],[]
    def charge(y,z):
        return 0 if y==z else ceil(abs(y-z))+lam
    for i,j in pairs:
        d = abs(v[i]-v[j])
        ds.append(d)
        small = paths(aux,B,i,j,stats)
        # Each pair consists of an occurrence in the first list (tail)
        # and one in the second (head). A set of sites would lose copies.
        matched,wrong = [],[]
        for start,stop,chain in small:
            assert positions[stop]-positions[start] == len(chain)*(v[i]-v[j])
            for k,x in enumerate(chain):
                y = chain[k-1]
                left,right = positions[add(x,j)],positions[add(y,i)]
                if k: assert left == right
                else: assert (left,right) == (positions[start],positions[stop])
                matched.append((left,right))
                wrong.append((left,positions[add(chain[(k+1)%len(chain)],i)]))
        for data in (matched,wrong):
            assert Counter(x for x,_ in data) == Counter(y+v[j] for y in samples)
            assert Counter(x for _,x in data) == Counter(y+v[i] for y in samples)
        assert sum(x!=y for x,y in matched) == len(small)
        assert sum(abs(x-y) for x,y in matched) == B**a*d
        price = sum(charge(x,y) for x,y in matched)/B**a
        assert price <= d+2*M/B
        if sum(charge(x,y) for x,y in wrong) > B**a*(d+2*M/B):
            stats["wrong chain match caught"] += 1
        large = paths(cells,K,i,j,stats)
        assert sum(abs(positions[u]-positions[w]) for u,w,_ in large) == K**a*d
        for u,w,chain in large:
            actual = sum(abs(g[add(x,i)]-g[add(x,j)]) for x in chain)
            assert actual >= abs(g[u]-g[w]) >= abs(positions[u]-positions[w])-2*B*D
        for x in cells:
            ell = abs(g[add(x,i)]-g[add(x,j)])
            assert ell <= d+3*delta
            whole.append((ell,d))
            upper.append(max(0,ell-d))
    Gamma=sum(ds)
    q=Gamma-delta/2
    gamma=q-3*delta
    assert gamma>0
    assert sum(ell for ell,_ in whole)>=K**a*gamma-4*len(pairs)*K**(a-1)*B*D
    errors=sum(abs(ell-d) for ell,d in whole)
    assert errors==sum(d-ell for ell,d in whole)+2*sum(upper)
    assert errors/K**a<=Gamma-gamma+4*len(pairs)*D/H+6*len(pairs)*delta
    assert any(ell<d for ell,d in whole) and any(ell>d for ell,d in whole)
    stats["unrounded placements"]+=1


def translated(m,s,b,stats):
    """After rounding compare the actual directed multiset at anchored
    ends with b^(m-1) copies of the grid of side s, before and after grouping."""
    N,J,L = s*b,(s*b)**(m-1),s**(m-1)
    assert J == L*b**(m-1)
    cells = grid(m,N)
    coarse = grid(m,s)
    assert len(cells) == N*J
    v = [(5,3),(-1,0),(3,0),(1,0)][:m]
    f = {}
    for y in grid(m,N+1):
        if 0 in y or N in y:
            f[y] = 'A', tuple(t//b for t in y)
        else:
            f[y] = 'H', y
    P0 = Counter(f[x] for x in cells)
    Q0 = Counter({('A',x):b**(m-1) for x in coarse})
    phases,references = [],[]
    points = {('A',x):location(x,v) for x in grid(m,s+1)}
    if len(set(points.values())) < len(points):
        stats["grids with repeated anchor locations"] += 1
    for i in range(m):
        P = Counter(f[add(x,i)] for x in cells)
        Q = Counter({('A',add(x,i)): b**(m-1) for x in coarse})
        assert P0 + Q == P + Q0
        assert sum(P.values()) == N*J and sum(Q.values()) == s*J
        hits = sum(a for (kind,_),a in P.items() if kind == 'A')
        assert hits == N**m-(N-1)**m <= m*J
        assert all((f[add(x,i)][0]=='A') == (x[i]==N-1 or any(x[k]==0 for k in range(m) if k!=i))
                   for x in cells)
        phases.append(P)
        references.append(Q)
        stats["paired faces"] += 1

    for i,j in combinations(range(m),2):
        starts,ends = Counter(),Counter()
        by_index,by_site = Counter(),Counter()
        collapsed = 0
        for u,w,chain in paths(cells,N,i,j,stats):
            U,W = f[u],f[w]
            assert U[0]==W[0]=='A'
            starts[U] += 1
            ends[W] += 1
            assert (U==W) == (points[U]==points[W])
            if U==W:
                collapsed += 1
                continue
            by_index[U,W] += 1
            by_site[points[U],points[W]] += 1
        assert collapsed == (b-1)*N**(m-2)
        expected,grouped = Counter(),Counter()
        for u,w,chain in paths(coarse,s,i,j,stats):
            U,W = ('A',u),('A',w)
            expected[U,W] += J//L
            grouped[points[U],points[W]] += J//L
            if u[i]==0 and u[j]==s:
                assert by_index[U,W] == b**(m-1)
        assert by_index == expected and by_site == grouped
        assert sum(by_site.values()) == (2*s-1)*s**(m-2)*(J//L)
        if len(grouped)<len(expected):
            stats["distinct wires at repeated positions"] += 1
        assert ends + phases[j] == starts + phases[i]
        assert ends + references[j] == starts + references[i]
        assert by_site != Counter({(q,p):n for (p,q),n in by_site.items()})
        for k in (0,1):
            assert coord_sum(ends,points,k)-coord_sum(starts,points,k) == J*s*(v[i][k]-v[j][k])
        stats["rounded pair comparisons"] += 1
        stats["projected zero wires"] += collapsed
    stats["rounded placements"] += 1


def coupled(m,H,b,stats):
    """Read one table of offsets at raw vertices and rounded sites."""
    s=H*H
    N,B=s*b,H*b
    offsets=[(z,j) for z in grid(m,B) for j in range(b)]
    for x in ((0,)*m,(b-1,)*m,(N-1,)*m):
        columns=[tuple(a+c for a,c in zip(x,z)) for z,_ in offsets]
        for div in (1,b):
            def place(t):
                return tuple(c//div for c in t)
            for i in range(m):
                wanted=Counter(place(add(row,i)) for row in columns)
                built=Counter()
                wrong=Counter()
                shifts=0
                for (z,j),row in zip(offsets,columns):
                    source=add(row,i,b if j==b-1 else 0)
                    step=source[i]-x[i]
                    target=add(row,i,(j+1 if step==0 else min(step,B))-z[i])
                    assert abs(source[i]-target[i])<b
                    assert abs(place(source)[i]-place(target)[i])<=b//div
                    assert place(add(row,i,b))==add(place(row),i,b//div)
                    built[place(target)]+=1
                    wrong[place(source)]+=1
                    shifts+=source!=target
                assert built==wanted
                assert shifts==2*(b-1)*B**(m-1)
                assert F(shifts,len(columns))<=F(2,B)
                if b>1 and div==1:
                    assert wrong!=wanted
                    stats["unmoved faces caught"]+=1
                stats["common offset lists"]+=1
                stats["repeated vectors"]+=len(columns)-len(built)


def least(test):
    lo,hi = 1,2
    while not test(hi):
        lo,hi = hi,hi*2
    while hi-lo>1:
        mid = (hi+lo)//2
        if test(mid): hi=mid
        else: lo=mid
    assert test(hi) and (hi==2 or not test(hi-1))
    return hi


def parameters():
    """One H handles both estimates, including a sharp strict boundary."""
    D,M,w0=36,3,1
    def fits(H,delta):
        return F(1,H**2)+F(2*w0*D,H)<=delta/2 and F(4*M*D,H)<delta
    for eta in (F(1),F(1,10**6),F(1,10**24)):
        # Gamma=2+sqrt(2), with q on its lower side.
        delta=eta/(13*M)
        n=ceil(2/delta)
        q=2+F(isqrt(2*n*n),n)
        assert (q-2)**2<2<(q+delta-2)**2 and q>3*delta
        H=least(lambda t:fits(t,delta))
        assert 4*delta+F(4*M*D,H)+6*M*delta<eta
        print("Common scale, eta and least H",eta,H)
    for k in (1024,2048,10**6):
        delta=F(4*M*D,k)
        assert least(lambda t:fits(t,delta))==k+1


if __name__ == "__main__":
    stats=Counter()
    independent_orders(stats)
    for a,H,b in ((2,2,1),(2,3,2),(3,2,1),(3,2,2),(4,2,1)):
        first_grid(a,H,b,stats)
    for m in range(2,5):
        for s in range(2,5):
            for b in range(1,4):
                translated(m,s,b,stats)
    for m,H,b in [(1,2,3),(2,2,2),(2,3,2),(3,2,1),(3,2,2)]:
        coupled(m,H,b,stats)
    for k in ("wrong order caught", "wrong chain match caught", "unmoved faces caught",
              "grids with repeated anchor locations", "distinct wires at repeated positions",
              "projected zero wires", "repeated vectors"):
        assert stats[k]>0, k
    for key in sorted(stats):
        print(key,stats[key])
    parameters()
