"""Check the site graph, recorded ranks, additive conditions and pair permissions."""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import product, permutations, combinations_with_replacement
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run Python without -O.")


DIMS=4
SITES=[(p,j) for p in range(1<<DIMS) for j in range(DIMS)]


def neighbours(s):
    p,j=s
    idx=p*DIMS+j
    last=len(SITES)
    return (divmod((idx-1)%last,DIMS),divmod((idx+1)%last,DIMS),(p^(1<<j),j))


def cables():
    return [(s,t) for s in SITES for t in neighbours(s) if s<t]


def at(words,s,t):
    return words[s,t] if s<t else words[t,s][::-1]


def permits_sorted(events):
    # Each reported header position and each cut must occur once on each side.
    counts=Counter(events)
    return all(counts[key,0]==counts[key,1]==1 for key,_ in events)


def verify_drawings(src=None,diag=None):
    if src is None:src=(Path(__file__).parent/'gap-recut.tex').read_text()
    if diag is None:diag=(Path(__file__).parent/'gap-diagonal.tex').read_text()
    assert 'from high to low' in diag and r'lower \(j\) bits are all one' in diag
    assert r'neighbours \(0,2,4\)' in src
    assert r'\gamma\le1+N\ell/2\le N\ell' in src
    panel=src[src.index(r'\art{fig:packets}'):].split(r'\stoppic')[0]
    items=re.findall(r'\d+/([0-3])/([01]{4})/([01]{4})/([01]{4})',panel)
    assert len(items)==4
    assert re.findall(r'\(a(\d)\)--\(a(\d)\)',panel)==[('0','1'),('1','2'),('2','3')]
    assert all(x in panel for x in (r'(0101,\j)',r'(a\j)--(b\j)',r'(prev)--(a0)',r'(a3)--(next)',r'\((0100,3)\)',r'\((0110,0)\)'))
    for j,(d,p,x,y) in enumerate(items):
        assert j==int(d) and neighbours((5,j))[2]==(int(p,2),j) and x==y[::-1]
    assert neighbours((5,0))[0]==(4,3) and neighbours((5,3))[1]==(6,0)
    pair=((5,1),(7,1))
    listing=sorted(set(z for s in pair for z in (s,*neighbours(s))))
    assert listing==[(p,j) for p in (5,7) for j in range(3)]
    assert [listing.index(t) for t in neighbours((5,1))]==[0,2,4]


def check_histories():
    assert 2*len(cables())==len(SITES)*3
    histories={p:format(p*3+2,'06b') for p in range(16)}
    def block(p):
        return histories[p]+''.join(histories[p^(1<<j)] for j in range(DIMS))
    words={(s,t):block(s[0])+'00'+block(t[0])[::-1] for s,t in cables()}
    length=len(block(0))
    def good():
        for s in SITES:
            p,j=s
            edges=[at(words,s,t) for t in neighbours(s)]
            row=edges[0][:length]
            if any(w[:length]!=row or w[length:-length]!='00' for w in edges):
                return False
            if j and row!=edges[0][::-1][:length]:
                return False
            if row[(j+1)*6:(j+2)*6]!=edges[2][::-1][:6]:
                return False
            if not j and row[:6]!=histories[p]:
                return False
        return True
    assert good()
    count=0
    for key,old in words.items():
        for i,u in enumerate(old):
            words[key]=old[:i]+str(1-int(u))+old[i+1:]
            assert not good()
            count+=1
        words[key]=old
    print('Rejected changes to cable histories',count)


def check_pairs():
    # Each gate has two input bits. A code records the two values, not just
    # their sum or a truth bit. The input can be any word of length three.
    inputs=list(product((0,1),repeat=3))
    words=list(product((0,1),repeat=2))
    def run(x):
        a=(x[0],x[1])
        b=(a[0]^a[1],x[2])
        c=(b[0]&b[1],a[0]|a[1])
        if all(c):return (a,b,c)
    def addresses(x,record):
        for j,word in enumerate(record):
            for i,key in enumerate(x+record[:j+1]):
                yield j,i,word,key
    accepted={x:run(x) for x in inputs if run(x)}
    allowed={z for x,u in accepted.items() for z in addresses(x,u)}
    for x in inputs:
        matches=[u for u in product(words,repeat=3) if all(z in allowed for z in addresses(x,u))]
        assert matches==([accepted[x]] if x in accepted else [])
    assert len(accepted)==2
    # Each pair can come from a different accepted computation. A legal slot
    # must nevertheless have exactly one list of complete input words.
    from math import prod
    for x in inputs:
        score=sum(prod(int(z in allowed) for z in addresses(x,u)) for u in product(words,repeat=3))
        assert score==int(x in accepted)
    compact=''.join((Path(__file__).parent/'gap-recut.tex').read_text().split())
    assert r'\sum_w\prod_{p\in\mathcalQ(z,w)}\mathbf1_{\{p\in\mathcalA_f\}}=\mathbf1_{\{z\\mathrm{is\legal}\}}' in compact

    for x in inputs:
        for n in product(range(5),repeat=3):
            assert all(n[i]-16*x[i]<=0 for i in range(3))==all(b or not k for b,k in zip(x,n))
    for c,b in product(range(17),repeat=2):
        assert (b<=1 and b<=c and c<=16*b)==(b==int(c>0))
    print('Verified uniqueness of the computation for each input with one allowed list')


def ordinary_slots():
    # The first coordinate separates reports, rank rows and interior records.
    # Two interior records with the same contents can belong to different groups.
    kinds = ((0,0,1),(1,0,1),(2,0,1),(2,1,1))
    blank = (3,0,0)
    N, L = 2, 2
    names = set()
    for r in range(N*L+1):
        for rows in combinations_with_replacement(kinds,r):
            padded = rows+(blank,)*(N*L-r)
            # These are exactly the adjacent tests, including the join of the
            # two addresses. Permuting identical rows makes no new choice.
            valid = [u for u in set(permutations(padded))
                     if all(a<=b for a,b in zip(u,u[1:]))]
            assert valid == [padded]
            assert padded not in names
            names.add(padded)
            for bits,i in product(product(range(2),repeat=N),range(N*N+1)):
                plan = [(padded[p*L:(p+1)*L],(p,bits[p],i)) for p in range(N)]
                assert all(len(entries)==L for entries,_ in plan)
                assert [hdr for _,hdr in plan]==[(p,bits[p],i) for p in range(N)]
                assert Counter(t for entries,_ in plan for t in entries if t!=blank)==Counter(rows)
    # Sorting within each address alone would also accept this permutation.
    swapped = (kinds[2],kinds[3],kinds[0],kinds[1])
    assert all(swapped[p*L]<=swapped[p*L+1] for p in range(N))
    assert swapped[L-1]>swapped[L]
    assert len(names)==70
    src=''.join((Path(__file__).parent/'gap-recut.tex').read_text().split())
    assert r'O(P_*\logh)+P_T=NL_*\big(O(h^{-9\delta/10}\logh)+h^{-2\delta/5}\big)\leNL_*' in src
    print('Ordered multisets with repeated rows, group names and distinct input slots',len(names))


def scales():
    beta,delta,mu=10**1000,10**900,10**1400
    ell=10**6
    k=10**700
    assert beta-delta-(beta-delta//10)==-9*delta//10
    assert beta-delta//2-(beta-delta//10)==-2*delta//5
    assert ell>30000
    assert mu>12*beta+ell+delta
    assert 2*delta*769+769*8<10**950
    assert ell+10**950+2*delta<beta
    assert 10**10+ell+5<delta
    assert ell+201<10**610
    assert 2*k+10**710+3*ell<delta//20
    assert 2*10**600+10**610<k
    assert 10016+1<30000
    assert 2*ell<delta//10
    assert 2*10**710+6*ell<delta//20
    print("Checked fixed exponents for lengths, volumes and address encodings")

def ranks_ok(entries):
    data = sorted((key, r, t, k, s) for t,(key,k,r,s) in enumerate(entries))
    for j,(key,r,t,k,s) in enumerate(data):
        if not 0 <= r < k:
            return False
        if not j or data[j-1][0] != key:
            if r != 0:
                return False
        else:
            _,u,_,k0,z = data[j-1]
            if k != k0 or not ((u==r and z==s) or (u+1==r and z<s)):
                return False
        if j+1==len(data) or data[j+1][0]!=key:
            if r+1 != k:
                return False
    return True


def rank_trials():
    good = [(21,3,0,2),(21,3,1,8),(21,3,1,8),(21,3,2,9),(12,1,0,8)]
    assert ranks_ok(good[::-1])
    assert not ranks_ok(good[1:])
    assert not ranks_ok([good[0],*good[3:]])
    assert not ranks_ok([*good,(21,3,1,7)])
    assert not ranks_ok([*good,(21,4,1,8)])
    for extra in ((21,3,2,7),(21,3,2,8),(21,3,3,10)):
        assert not ranks_ok(good[:3]+[extra])
    print("Gaps, order, repeated ranks and independent keys checked.")



def panels(fillers=0, steps=2):
    """A path with its header, three cable intervals and optional extra vertices."""
    from check_separator import run
    n = 3
    head = 16
    size = head+3*n+fillers
    vertices = [(s,i) for s in SITES for i in range(size)]
    internal = [((s,i),(s,i+1)) for s in SITES for i in range(size-1)]
    cable = [((s,head+n*neighbours(s).index(t)+i),
              (t,head+n*neighbours(t).index(s)+n-1-i))
             for s,t in cables() for i in range(n)]
    edges = internal + cable
    index = {v:i for i,v in enumerate(vertices)}
    # The marked terminal is port zero of a path in each panel.
    # Entering through port 3 visits port 0 before leaving by port 1.
    mate=list(range(4*len(vertices)))
    for row,pa,pb in ((internal,1,3),(cable,0,0)):
        for a,b in row:
            p,q=4*index[a]+pa,4*index[b]+pb
            assert mate[p]==p and mate[q]==q
            mate[p],mate[q]=q,p
    hist = {v:[v] for v in vertices}
    for _,_,data in run(mate,2,steps):
        groups=defaultdict(list)
        for v,k in zip(vertices,data[1]):
            g=vertices[k]
            groups[g].append(v)
            hist[v].append(g)
    key = {v:g for g,part in groups.items() for v in part}
    assert max(map(len,groups.values())) < size
    cut = [(u,v) for u,v in edges if key[u]!=key[v]]
    assert any(key[u]==key[v] for u,v in cable)
    assert any(key[u]!=key[v] for u,v in cable)
    ranks = defaultdict(set)
    reports = defaultdict(list)
    for s,i in vertices:
        ranks[key[s,i]].update((s,*neighbours(s)))
    near = {g:set(ids) for g,ids in ranks.items()}
    for u,v in cut:
        for a,b in ((u,v),(v,u)):
            s = a[0]
            reports[key[a]].extend((s,*neighbours(s)))
            for end in (a,b):
                reports[key[a]].extend(z[0] for z in hist[end])
            ranks[key[a]].update(z[0] for z in hist[b])
    if fillers:
        # The opposite history can use a site in neither the actual
        # part nor any of its three-neighbour lists.
        extra_sites={t[0] for u,v in cut for a,b in ((u,v),(v,u))
                     for t in hist[b] if t[0] not in near[key[a]]}
        assert extra_sites and (2,2) in extra_sites
        print("Opposite histories add",len(extra_sites),"distinct sites")
    entries = []
    extra = 0
    for g,names in ranks.items():
        assert set(reports[g]) == names
        present = {a[0] for a in groups[g]}
        extra += len(names-present)
        ids = {s:j for j,s in enumerate(sorted(names))}
        entries += [(g,len(names),ids[s],s) for s in reports[g]]
    assert extra and ranks_ok(entries)
    lookup = {(g,j):s for g,k,j,s in entries}
    def encode(v):
        g = key[v]
        return (g,sorted(ranks[g]).index(v[0]),v[1])
    book = {v:encode(v) for v in vertices}
    # Recover every actual site from a rank in the displayed table.
    for v,(g,j,i) in book.items():
        assert (lookup[g,j],i)==v
    assert len(set(book.values()))==len(vertices)
    assert all(g in part for g,part in groups.items())
    assert all(key[u]!=key[v] for u,v in cut)
    reports = [(("cut",u,v),b) for u,v in cut for b in (0,1)]
    assert permits_sorted(reports)
    assert not permits_sorted(reports[1:])
    assert not permits_sorted(reports+[reports[0]])
    print("Sites, vertices, parts, cut edges and off-part ranks",
          len(SITES), len(vertices),len(groups),len(cut),extra)
    return book, cable


def verify_reports():
    panels(fillers=63,steps=3)
    book, cable = panels()
    # Three-bit words, six free bits on one cycle edge and one bit-flip edge.
    # A second state at the first site can reverse the sign. Other words
    # are fixed independently, with no required agreement around the cycle.
    s0 = (0,0)
    left,right,cross = neighbours(s0)
    fixed = {e:format((i*i+3*i+1)%8,"03b") for i,e in enumerate(cables())}
    result = defaultdict(Fraction)
    restored = defaultdict(Fraction)
    terms = set()
    cancels = 0
    for x,I in product(range(2),repeat=2):
        hdr = {(p,j):str(x if p==j==0 else 0)+format(p,"04b")+format(j,"02b")+format(I,"09b")
               for p,j in SITES}
        official = [(("header",s,i,bit),0)
                    for s in SITES for i,bit in enumerate(hdr[s])]
        incoming = [(label,1) for label,_ in official]
        assert permits_sorted(official+incoming)
        assert not permits_sorted(official+incoming[1:])
        assert not permits_sorted(official+incoming+[incoming[0]])
        for r,t in product(range(8),repeat=2):
            w = {**fixed,(s0,right):format(r,"03b"),(s0,cross):format(t,"03b")}
            direct = [(-1)**(x+I+hidden*((r+t)%2)) for hidden in range(2)]
            result[x] += Fraction(sum(direct),2**I)
            cancels += sum(direct)==0
            bits = {}
            for s in SITES:
                z = hdr[s]+''.join(at(w,s,u) for u in neighbours(s))
                bits.update({book[s,i]:bit for i,bit in enumerate(z)})
            assert all(bits[book[a]]==bits[book[b]] for a,b in cable)
            # The restored site has one row at every position, including
            # position zero, even when the later group root is elsewhere.
            rows = {s:''.join(bits[book[s,i]] for i in range(25)) for s in SITES}
            assert all(rows[s][:16]==hdr[s] for s in SITES)
            for s,u in cables():
                off = 16+3*neighbours(s).index(u)
                assert rows[s][off:off+3]==w[s,u]
            for hidden in range(2):
                R = rows[s0]
                sign = (-1)**(int(R[0])+int(R[15])+hidden*(int(R[21])+int(R[24])))
                assert sign==direct[hidden]
                restored[x] += Fraction(sign,2**int(R[7:16],2))
                tag = (x,I,R[19:25],hidden)
                assert tag not in terms
                terms.add(tag)
    assert restored==result=={0:32,1:-32} and cancels==128 and len(terms)==512
    print("Signed assignments and cancelling pairs",len(terms),cancels,dict(restored))



if __name__=='__main__':
    verify_drawings()
    rank_trials()
    check_histories()
    check_pairs()
    verify_reports()
    ordinary_slots()
    scales()
