"""Integer-only examples for the two optional arguments. No RH search is run."""
if not __debug__:
    raise SystemExit("Run without -O so the checks are active.")
from paper_test import pieces, labelled_pages
import re
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial


O, V = (0, 0), (1, 0)


def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def contains(points, v=V):
    """Direct hull membership, including degenerate segments and a singleton."""
    pts = sorted({O, *points})
    if v in pts:
        return True
    for a, b in combinations(pts, 2):
        if cross(a, b, v) == 0 and all(min(x,y) <= z <= max(x,y)
                                        for x,y,z in zip(a,b,v)):
            return True
    for a,b,c in combinations(pts, 3):
        if cross(a,b,c) == 0:
            continue
        signs = (cross(a,b,v), cross(b,c,v), cross(c,a,v))
        if min(signs) >= 0 or max(signs) <= 0:
            return True
    return False


def meet_normal(points):
    """Independent test for V=(1,0). All g=(1,t) directions, by rational cells."""
    cuts = sorted({Fraction(1-a,b) for a,b in points if b})
    return (cuts if not cuts else [cuts[0]-1, cuts[-1]+1, *cuts,
        *((x+y)/2 for x,y in zip(cuts,cuts[1:]))]) or [Fraction(0)]


def figure_test():
    src = pieces["copy-criterion"]
    page = labelled_pages()
    assert page["th:free-copy"] == page["fig:copy-region"]
    assert page["fig:copy-region"] < page["th:copy-cuts"] <= page["cor:copy-queries"]
    coords = {name:(Fraction(x,35),Fraction(y,35)) for name, a,b in
              re.findall(r"\\coordinate \((\w)\) at \((-?\d+),(-?\d+)\);",src)
              for x,y in [(int(a),int(b))]}
    assert coords == {"o":O,"v":V,"r":(1,-1),"s":(0,1),"a":(1,1),"b":(2,-1)}
    r,s,a,b = [coords[k] for k in "rsab"]
    assert all(a0+a1==2*v for a0,a1,v in zip(a,r,V))
    assert all(b0+b1==2*v for b0,b1,v in zip(b,s,V))
    assert tuple((x+y)/2 for x,y in zip(r,s)) == (Fraction(1,2),0)
    assert r"(17.5,0)circle" in src and r"densely dashed] (r)--(s)" in src
    paths = ["(o)--(r)--(a)--(s)--cycle","(o)--(r)--(b)--(s)--cycle",
             "(o)--(r)--(v)--(s)--cycle","(s)--(v)--(r)--cycle"]
    assert all(p in src for p in paths)
    assert not contains([r,s])
    def values(x):
        p,q=x
        return {r:(p+q)%8,s:(p+q)%8,a:p,b:q}
    rows = {x:values(x) for x in product(range(8),repeat=2)}
    pairs = [(x,y) for x,y in product(rows,repeat=2) if (rows[x][r]==0)!=(rows[y][r]==0)]
    supports = Counter(frozenset(t for t in rows[x] if rows[x][t]!=rows[y][t]) for x,y in pairs)
    assert len(rows)==64 and len(pairs)==2*8*56
    assert set(supports)=={frozenset((r,s,t)) for t in (a,b)}|{frozenset((r,s,a,b))}
    assert all(contains(p) for p in supports)
    assert not all(contains(p-{b}) for p in supports)
    # The asserted intersection is the quadrilateral O,R,V,S.
    for i,j in product(range(-4,21), range(-12,13)):
        point = (Fraction(i,8),Fraction(j,8))
        assert all(contains(p, point) for p in supports)==contains([r,V,s], point)
    for part in (r"\#\{\pi:\pi y=z\}=\#\{\pi:\sigma(\pi)y=z\}",
                 r"D(\sigma)\le \frac{n}{2T^2}",r"D(\sigma)\le rn/(2T^2)",
                 r"8^{nr}",r"2^r\ge n",r"\(100\)",r"\(010\)",r"\(001\)"):
        assert part in src, part
    print("Figure and zero test:",len(rows),"rows,",len(pairs),
          "ordered pairs with unequal answers, two minimal hulls.")



def partial_sums():
    """Test the partial-sum application of the hull criterion on full groups."""
    src=''.join(pieces['copy-criterion'].split())
    for token in (r'K\subseteqK_i\veeK_j',r'\sum_{i\inA}x_i',r'G^I'):
        assert token in src,token
    pool=[(1,-1),(1,1),(2,-1),(0,1),(0,-2)]
    trials=0
    for m in (2,3,4):
        for sites in permutations(pool,3):
            for subset in product((False,True),repeat=3):
                # K is the segment [O,V] on which the total is recorded.
                test=all(contains([sites[i],sites[j]]) for i in range(3) if subset[i]
                         for j in range(3) if not subset[j])
                if not test:
                    continue
                # Every difference of two rows is a row. A nonzero change of
                # the total already distinguishes the row at V.
                for diff in product(range(m),repeat=3):
                    if sum(diff)%m or not sum(x for x,b in zip(diff,subset) if b)%m:
                        continue
                    assert any(x and b for x,b in zip(diff,subset))
                    assert any(x and not b for x,b in zip(diff,subset))
                    assert contains([p for x,p in zip(diff,sites) if x])
                    trials+=1
    assert trials
    print("Partial sums with a fixed total:",trials,"nonzero changes checked.")


def additive_tests():
    places = [(1,-1),(1,1),(2,-1),(0,1)]
    assert not contains([places[0],places[3]])
    trials = assignments = 0
    for m in (2,4,6,8):
        xs = list(product(range(m), repeat=2))
        def add(x,y):
            return tuple((u+v)%m for u,v in zip(x,y))
        def sub(x,y):
            return tuple((u-v)%m for u,v in zip(x,y))
        z = {x:sum(x)%m for x in xs}
        f = {x:(z[x],x[0],x[1],z[x]) for x in xs}
        assert all((a-(z[a,b]-b))%m == ((z[a,b]-a)-b)%m == 0 for a,b in xs)
        assignments += len(xs)
        for mask in product((False,True), repeat=4):
            inds = [i for i in range(4) if mask[i]]
            dirs = meet_normal([places[i] for i in inds])
            good = {h:contains([places[i] for i in inds if f[h][i]]) for h in xs}
            for out in (z, {x:int(z[x] == 0) for x in xs},
                        {x:z[x]%2 for x in xs}, {x:x[0]*x[1]%m for x in xs}):
                periods = {h for h in xs if all(out[add(x,h)]==out[x] for x in xs)}
                hull = all(good[sub(y,x)] for x,y in product(xs,repeat=2) if out[x]!=out[y])
                orbit = all(good[h] for h in xs if h not in periods)
                visible = True
                for t in dirs:
                    seen = [i for i in inds if places[i][0]+t*places[i][1] >= 1]
                    fibres = {}
                    for x in xs:
                        code = tuple(f[x][i] for i in seen)
                        if fibres.setdefault(code,out[x]) != out[x]:
                            visible=False
                            break
                assert hull == orbit == visible
                trials += 1
                if out == z:
                    assert hull == (mask[0] and mask[1] and mask[2] and mask[3])
            # Construct the independent hidden part at every failing cut.
            for t in dirs:
                seen = [i for i in inds if places[i][0]+t*places[i][1] >= 1]
                code = {x:tuple(f[x][i] for i in seen) for x in xs}
                reps, lift = {}, {}
                for x in xs:
                    reps.setdefault(code[x],x)
                    if code[x] == code[O]:
                        lift.setdefault(z[x],x)
                pairs = set()
                for x in xs:
                    b=z[sub(x,reps[code[x]])]
                    c=sub(x,lift[b])
                    assert code[c] == code[x] and add(c,lift[b]) == x
                    assert z[sub(c,reps[code[c]])] == 0
                    pairs.add((c,b))
                assert len(pairs) == len({c for c,_ in pairs})*len(lift) == len(xs)
        # Delete the site with b and take g=(1,1/2). Only a is visible.
        assert [i for i in (0,1,3) if 2*places[i][0]+places[i][1]>=2] == [1]
    print('Hull, directions, periods and the hidden coordinate:',trials,'instances on',assignments,'inputs.')


def apply(pi,y):
    z = [None]*len(y)
    for i, v in enumerate(y):
        z[pi[i]] = v
    return tuple(z)


def digit_words(n):
    return list(product((0,1), repeat=n))


def sparse_example(n):
    # For three positions the three cyclic shifts suffice, each used twice.
    # For longer words substitute, within each coset, the even permutation
    # list twice for all permutations on the first three input positions.
    pi = list(permutations(range(n)))
    def change(p):
        a,b,c = sorted(p[:3])
        key = {v:i for i,v in enumerate((a,b,c))}
        i=key[p[0]]
        return ((a,b,c)[i],(a,b,c)[(i+1)%3],(a,b,c)[(i+2)%3])+p[3:]
    sigma = {p:change(p) for p in pi}
    assert len(set(sigma.values()))*2 == factorial(n)
    triples = [(p,y,apply(p,y),apply(sigma[p],y)) for p in pi for y in digit_words(n)]
    assert Counter((y,z) for _,y,z,_ in triples)==Counter((y,z) for _,y,_,z in triples)
    assert any(z!=w for _,_,z,w in triples)
    if n==3:
        assert set(Counter(sigma.values()).values())=={2}
        first,second,last=(1,0,0),(0,1,0),(0,0,1)
        def both(p):
            return apply(p,first)==first and apply(p,second)==last
        assert sum(map(both,pi))==1 and sum(map(both,sigma.values()))==0
    # There are three copies of the key away from O. Test all 2^5 cuts.
    for mask in product((False,True),repeat=5):
        rows = []
        for j in (2,3):
            labels = Counter()
            for triple in triples:
                p,y = triple[:2]
                data=(p,p,p,y,triple[j])
                labels[tuple(x for x,k in zip(data,mask) if k)]+=1
            rows.append(labels)
        # Each used column has one entry 1 because O records the full pair.
        assert Counter(rows[0].values())==Counter(rows[1].values())
        if not (any(mask[:3]) and all(mask[3:])):
            assert rows[0]==rows[1]
    print('n =',n,'permutations',len(pi),'representatives',len(set(sigma.values())),
          'assignments',len(triples),'cuts checked',32)


def subset_trade():
    # Reproduce the equal-sum reduction on the six actual binary actions.
    keys = list(permutations(range(3)))
    words = digit_words(3)
    columns = [[int(apply(p,y)==z) for y in words for z in words] for p in keys]
    freq = [1]*6
    def matrix():
        return tuple(sum(a*b for a,b in zip(freq,c)) for c in zip(*columns))
    before = matrix()
    previous = {}
    for bits in product((0,1),repeat=6):
        code=tuple(sum(a*b for a,b in zip(bits,c)) for c in zip(*columns))
        if code in previous:
            d=[x-y for x,y in zip(previous[code],bits)]
            m=min(freq[i] for i,x in enumerate(d) if x>0)
            freq=[a-m*b for a,b in zip(freq,d)]
            break
        previous[code]=bits
    assert matrix()==before and sorted(freq)==[0,0,0,2,2,2]
    print('Equal subset sums at n = 3 preserve all 64 counts. New multiplicities:',freq)


def several_words():
    # With two binary words, five positions have at most four labels.
    # Retain only even permutations, each with multiplicity two.
    keys = list(permutations(range(5)))
    def even(p):
        return p if not sum(a>b for a,b in combinations(p,2))%2 else (p[1],p[0])+p[2:]
    short = list(map(even,keys))
    assert set(Counter(short).values()) == {2} and len(set(short)) == 60
    words = digit_words(5)
    def transcript(p,y):
        first=apply(p,y)
        next_word=tuple(a^b for a,b in zip(first,y))
        return first,apply(p,next_word)
    for y in words:
        assert Counter(transcript(p,y) for p in keys)==Counter(transcript(p,y) for p in short)
        for t in words:
            def count(family):
                return Counter((apply(p,y),apply(p,t)) for p in family)
            assert count(keys) == count(short)
    names = [tuple((i>>j)&1 for i in range(5)) for j in range(3)]
    def named(p):
        return tuple(apply(p,y) for y in names)
    assert len(set(map(named,keys))) == 120
    assert len(set(map(named,short))) == 60
    print("n = 5. All 1024 input pairs agree, as do 32 adaptive strategies."
          " Three position labels separate the two families.")


if __name__ == '__main__':
    figure_test()
    additive_tests()
    partial_sums()
    subset_trade()
    several_words()
    for n in (3,4,5,6):
        sparse_example(n)
    assert Fraction(17,20) == 170*Fraction(1,200) < 1-Fraction(4,30)
    assert (300+Fraction(1,600))**2 > 300**2+1
