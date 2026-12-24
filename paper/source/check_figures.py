"""Compare coordinates and labels in the loaded figures with exact arithmetic."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial, isqrt, log, log2
import re
from paper_test import body, figures, labelled_pages, pieces

def foreach(names, tex=body):
    # Allow multi-line data and nested groups, stopping before the loop body.
    pat = r"\\foreach\s+" + re.escape(names) + r"\s+in\s*\{((?:[^{}]|\{[^{}]*\})*)\}"
    matches = re.findall(pat, tex)
    assert len(matches) == 1, (names,matches)
    return re.sub(r"\s+", "", matches[0])

def panel(name):
    parts = body.split(r"\art{fig:" + name + "}")
    assert len(parts) == 2, name
    return parts[1].split(r"\stoppic", 1)[0]

pages = labelled_pages()
assert [pages[f] for f in figures] == sorted(pages[f] for f in figures)
assert pages["fig:phases"] < pages["fig:mass-window"] < pages["fig:pitch"]
keys = re.findall(r"\\getrefnumber\{(fig:[^}]+)\}",body)
if keys:
    assert keys == [key for name in figures for key in (name,name)]
print(f"All {len(figures)} numbered figures match the printed order.")


# The graph is an author-selected set of proof dependencies. Test the drawn
# edges themselves and the link rectangles in the PDF. These checks concern
# the topology and the references. The mathematical uses are checked by hand.
def check_dependencies():
    from collections import Counter
    from graphlib import TopologicalSorter
    from pypdf import PdfReader
    from audit import landmarks
    from paper_test import pdf, pieces, source

    _, marks, _, _ = landmarks(source)
    raw = pieces["dependencies"]
    diagram = raw.split(r"\stoppic}")[0]
    nodes = re.findall(r"\\node\[(?:result|key)\]\s+\((\w+)\)", diagram)
    assert len(nodes) == len(set(nodes))
    successors = {n: set() for n in nodes}
    arrows = re.findall(r"\\draw\[edge\] ([^;]+);", diagram)
    for path in arrows:
        a, b = re.findall(r"\((?:\[[^]]+\])?(\w+)(?:\.[a-z ]+)?\)", path)
        assert b in successors and b not in successors[a], path
        successors[a].add(b)
    assert {v for v in successors if not successors[v]} == {"rh"}
    # In a finite acyclic graph, every path extends to a sink.
    assert list(TopologicalSorter(successors).static_order())[0] == "rh"
    # Check the actual arrows. The exceptional-length result first gives
    # the one-vector bound. It no longer feeds the phase lemma separately.
    direct = {
        "finite": set(), "prices": {"finite"}, "insert": {"prices"},
        "obstruction": {"finite"}, "motion": {"insert"}, "quadratic": {"motion"},
        "gap": {"obstruction","prices"}, "plane": {"gap","quadratic"},
        "shared": {"plane"}, "regular": {"shared","motion"}, "height": {"regular"},
        "local": {"height"}, "tests": {"local"}, "mask": {"tests"}, "projection": set(),
        "split": {"tests"}, "copy": {"mask"}, "valuation": {"mask","projection","transfer"},
        "permute": {"split"}, "digits": {"permute","copy"}, "primes": {"valuation"},
        "recover": {"digits"}, "multi": {"digits","transfer"}, "transfer": set(),
        "strip": {"multi"}, "ranges": {"strip","primes"}, "lift": {"recover"},
        "cost": {"ranges"}, "lower": {"lift"}, "upper": {"cost"}, "prime": {"lower","upper"},
        "average": {"prime"}, "moment": {"average"}, "radius": {"moment"}, "rh": {"radius"},
    }
    assert set(nodes)==direct.keys()
    for v,needs in direct.items():
        assert {u for u in nodes if v in successors[u]} == needs, v
    assert r"Y_U>Y_*+13n" in diagram and r"Y_U<Y_*+4n" in diagram
    for node, label in [("permute", "prop:vertical"), ("permute", "eq:vertical-length"),
                        ("quadratic", "sec:quadratic-form"), ("plane", "sec:grid"),
                        ("prime", "th:moving"), ("average", "th:weighted"),
                        ("moment", "lem:phase"), ("radius", "th:radius")]:
        content = diagram.split(f"({node}) at", 1)[1].split(";", 1)[0]
        assert "ref{" + label + "}" in content, node
    refs = re.findall(r"\\(?:eq)?ref\{(th:[^}]+)\}", diagram)
    # The figure traces the proof through Section 17. Appendix C applies
    # two of its propositions and supplies no premise to any of the nodes.
    main = {t for t,d in marks.items() if t.startswith("th:") and d["section"].isdigit()}
    other = {t for t in marks if t.startswith("th:")} - main
    assert other == {"th:free-copy","th:copy-cuts"}
    assert set(refs) == main and len(main) == 15
    assert not any(marks[t]["section"] == "C" for t in re.findall(
        r"\\(?:eq)?ref\{([^}]+)\}", raw))
    assert all(n == 1 for n in Counter(refs).values())
    for node, label in [("digits", "th:digit"), ("multi", "th:digit-tag"), ("transfer", "sec:finite-tags")]:
        content = diagram.split(f"({node}) at", 1)[1].split(";", 1)[0]
        assert "ref{" + label + "}" in content, node
    links = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", raw)
    expected = Counter(marks[name]["destination"] for name in links)
    page = marks["fig:dependencies"]["page"]
    assert page == marks["end:proof"]["page"]+1 == marks["sec:scope"]["page"]-1
    assert marks['toc:outline']['page'] < marks['fig:proofmap']['page'] < marks['sec:opening']['page']
    assert [marks[k]['page'] for k in ('toc:main','notation:first','notation:second','th:rh')]==[2,3,4,5]
    assert marks['sec:local']['page']<=marks['sec:matrices']['page']
    assert marks['sec:reads']['page']<=marks['sec:sectors']['page']
    assert marks['sec:cost-plan']['page']<=marks['fig:word-count']['page']<marks['sec:comparisons']['page']
    assert marks['eq:finlabels']['page']<=marks['fig:shared-bit']['page']<marks['sec:heights']['page']
    reader = PdfReader(pdf)
    actual = Counter()
    for annot in reader.pages[page-1]["/Annots"]:
        a = annot.get_object()
        if a.get("/Subtype") == "/Link":
            assert a["/A"]["/S"] == "/GoTo"
            actual[a["/A"]["/D"]] += 1
    assert actual == expected, (actual-expected, expected-actual)
    named = reader.named_destinations
    for name in set(links):
        dst = named[marks[name]["destination"]]
        assert reader.get_destination_page_number(dst)+1 == marks[name]["page"], name
    print(f"Dependency graph on p. {page}: {len(set(refs))} theorems, {len(nodes)} nodes, "
          f"{len(arrows)} edges, unique sink Theorem 1, {len(links)} checked links.")

check_dependencies()

from collections import Counter
from itertools import combinations

def compact(s):
    return ''.join(s.split())


# Recover the equal pairs from each highlighted region, independently
# of the counts printed in the last row and the displayed residues.
def check_coincidences():
    drawing = panel('maplabels')
    row = [tuple(map(int, s.split('/'))) for s in foreach(r'\j/\t',drawing).split(',')]
    columns = [tuple(map(int,s.split('/'))) for s in
               foreach(r'\x/\p/\u/\v/\w',drawing).split(',')]
    bottom = [tuple(map(int,s.split('/'))) for s in foreach(r'\x/\r',drawing).split(',')]
    assert [y for _,y in row] == [5,7,11]
    assert [p for _,p,*_ in columns] == [2,4,8,3,9]
    assert [x for x,_ in bottom] == [x for x,*_ in columns]
    assert all(a < b for (a,_),(b,_) in zip(bottom,bottom[1:]))
    assert foreach(r'\y/\r',drawing).split(',') == [
        str(y)+'/'+s for (y,_),s in zip(row,(r'\u',r'\v',r'\w'))]
    data = compact(drawing)
    for mark in [r'at(20,\j){\(\t\)}',r'at(\x,\y){\(\r\)}',r'at(\x,11){\(\r\)}',r'\(\p\)']:
        assert mark in data,mark
    cells = {(x,y): value for x,p,*res in columns for (y,value) in row}
    marked = set()
    def add_group(points):
        assert len(points) >= 2 and len({x for x,_ in points})==1
        for left,right in combinations(points,2):
            key = (left[0],) + tuple(sorted((cells[left],cells[right])))
            assert key not in marked
            marked.add(key)
    rectangles = re.findall(r'\((\d+),(\d+)\)rectangle\((\d+),(\d+)\)',data)
    assert len(rectangles)==2
    for box in rectangles:
        a,b,c,d=map(int,box)
        add_group([(x,y) for x,y in cells if a<x<c and b<y<d])
    cx,radius=map(int,re.search(r'\((\d+),\\y\)circle\((\d+)pt\)',data).groups())
    ys=list(map(int,foreach(r'\y',drawing).split(',')))
    assert len(ys)==2 and all((cx,y) in cells for y in ys)
    add_group([(cx,y) for y in ys])
    connector = re.search(
        rf'\({cx+radius},{ys[0]}\)--\((\d+),{ys[0]}\)--\(\1,{ys[1]}\)--\({cx+radius},{ys[1]}\)', data)
    assert connector and cx+radius < int(connector[1]) < columns[-1][0]
    actual=set()
    for (x,p,*res),(_,count) in zip(columns,bottom):
        assert res==[v%p for _,v in row]
        pairs={(x,u,v) for (_,u),(_,v) in combinations(row,2) if (u-v)%p==0}
        assert count==len(pairs)
        actual.update(pairs)
    assert actual==marked
    assert [n for _,n in bottom]==[3,1,0,1,0]
    assert 2**sum(n for _,n in bottom[:3]) * 3**sum(n for _,n in bottom[3:])==48


def check_overview():
    drawing=panel('word-count')
    data=compact(drawing)
    # The two axes are ordered copies of the same three diagonal entries.
    entries = tuple(map(int,re.search(r'\\diag\((\d+),(\d+),(\d+)\)',
                                      compact(pieces['guide'])).groups()))
    assert entries==(1,2,24)
    exps=tuple((v & -v).bit_length()-1 for v in entries)
    for tokens in (r'\i/\a',r'\j/\b'):
        labels=[tuple(map(int,s.split('/'))) for s in foreach(tokens,drawing).split(',')]
        assert labels==list(enumerate(exps))
    for token in [r'\pgfmathtruncatemacro\sumab{\a+\b}',r'\ifnum\sumab=3',
                  r'({32+30*\i},{462-21*\j})rectangle({62+30*\i},{482-21*\j})',
                  r'at({47+30*\i},{472-21*\j}){\(\mathbf3\)}',
                  r'at({47+30*\i},{472-21*\j}){\(\sumab\)}',
                  r'at({47+30*\i},492){\(\a\)}',r'at(19,{472-21*\i}){\(\a\)}']:
        assert token in data,token
    grid={(47+30*i,472-21*j):a+b for i,a in enumerate(exps) for j,b in enumerate(exps)}
    assert {p for p,t in grid.items() if t==3}=={(47,430),(107,472)}
    counts=Counter(grid.values())
    shown=[r.split('/',3) for r in foreach(r'\x/\t/\n/\a',drawing).split(',')]
    assert [int(t) for _,t,_,_ in shown]==sorted(counts)
    assert [int(x) for x,_,_,_ in shown]==sorted({int(x) for x,_,_,_ in shown})
    for height,symbol in [(492,r'\t'),(467,r'\n'),(442,r'\a')]:
        assert r'at(\x,'+str(height)+r'){\('+symbol+r'\)}' in data
    left,lo,right,hi = map(int,re.search(
        r'\\fill\[pale\]\((\d+),(\d+)\)rectangle\((\d+),(\d+)\)',data).groups())
    assert lo<442<492<hi
    prices={}
    for x,t,n,value in shown:
        x,t,n=int(x),int(t),int(n)
        assert (left<x<right)==(t==3)
        assert n==counts[t]
        price=F(value.strip('{}'))
        assert price==F(n,2**t)
        prices[t]=price
    assert sum(prices.values())==sum(F(1,2**e) for e in exps)**2==F(169,64)
    assert prices[3]==F(2,8) and r'M_3\,2^{-3}=2/8=1/4' in data
    assert max(prices.values())==1 and {t for t,v in prices.items() if v==1}=={0,1}
    assert '(13/8)^2' in data and 't=0,1' in data

    # Parse the actual vertices and the two copies of the drawing.
    drawing=panel('shared-bit')
    data=compact(drawing)
    pts={k:(int(i),int(j)) for i,j,k in re.findall(
        r'(\d+)/(\d+)/([A-Z])',foreach(r'\xx/\yy/\name',drawing))}
    assert pts==dict(O=(0,0),A=(3,0),B=(3,4),C=(9,0),D=(3,8),E=(0,6))
    for prefix,origin in [('l',38),('r',254)]:
        assert (r'\coordinate('+prefix+r'\name)at({'+str(origin)+r'+12*\xx},{246+12*\yy})') in data
    assert foreach(r'\pt',drawing)=='lA,rC'
    assert foreach(r'\v',drawing)=='O,B,D,E'
    assert all(x in data for x in ['(lO)--(lB)--(lA)--cycle','(rA)--(rD)--(rC)--cycle',
                                   '(lB)--(lD)--(lE)--(lO)','(rA)--(rO)--(rE)--(rD)',
                                   r'\draw[past](lO)--node[aboveleft=1pt]{\(5\)}(lB)',
                                   r'\draw[past](rA)--(rD)', r'AD=8'])
    def length(pair):
        u,v=map(pts.get,pair)
        n=sum((x-y)**2 for x,y in zip(u,v))
        assert isqrt(n)**2==n
        return isqrt(n)
    assert [(e,length(e)) for e in ('OA','AB','OB','AC','CD','AD')]==[
        ('OA',3),('AB',4),('OB',5),('AC',6),('CD',10),('AD',8)]
    assert length('AC')+length('OA')==length('OC')
    assert length('AB')+length('BD')==length('AD')
    for a,b,c,cost in [('OA','AB','OB',1),('AC','CD','AD',4)]:
        u,v,w=map(length,(a,b,c))
        small,mid,large=sorted((u,v,w))
        assert small*small+mid*mid==large*large and F(u+v-w,2)==cost
        assert f'({u}+{v}-{w})/2={cost}' in data
    assert length('OC')+length('CD')-length('OB')-length('BD')==10
    assert sum((x-y)**2 for x,y in zip(pts['D'],pts['O']))==73<9**2

    # The list comes first. The upper tests constrain all its members,
    # whereas only one is selected after fixing the common prices.
    data=compact(panel('proofmap'))
    labels=['beforechoosingprices','Primedivisibility','Digitrecovery',
            r'\textbf{every}table',r'\boldsymbol{<4}',r'\textbf{some}table',r'\boldsymbol{>13}',
            'exceptionalsethasboundedlogarithmiclength','Thezerosinthestrip']
    assert [data.index(t) for t in labels]==sorted(data.index(t) for t in labels)
    # The same excess cost is compared with strict upper and lower bounds.
    assert foreach(r'\x/\a',panel('proofmap'))=='126/4,306/13'
    assert r'\draw[costray](126,139)--(19,139)' in data
    assert r'\draw[costray](306,139)--(413,139)' in data
    assert r'(\x,139)circle(2.9pt)' in data
    assert 'excesscostperoutput' in data.lower()
    assert r'\binomy{2^j}' in data and r'm\mathcalG(P)' in data
    assert r'Foronechoiceofprices,\textbf{every}' in data
    assert r'For\textbf{any}suchprices,\textbf{some}' in data
    assert r'\eqref{eq:list-margin}' in pieces['proof-structure']
    notation=compact(pieces['tensor-notation'].replace('\\ ',''))
    other=compact(pieces['price-notation'].replace('\\ ',''))
    for t in (r'U\le_*V',r'U=LVR^{\mathsfT}',r'x\sqsubseteqV',r'p(A),p(V)',r'W(S)\logq',
              r'\mathcalH(A),\HH(A)',r'P_v(A),\PP_v(A)',r'J_q(\barA),\JJ(\barA)',
              r'P,\mathcalG(P)',r'G_e(s)=\mathcalG(P_e(s))'):
        assert t in notation,t
    for t in (r'A\preceqB',r'R_Q(U)',r'J_{n,r}(a,b)',r'Y_U,Y_*',r'K_y,y',r'H_u(z),R_\alpha',
              r'W_k(x),B_k(u)',r'\mathcalS,\mathcalD,L_x'):
        assert t in other,t
    assert r'lift\(A\)integralat\(q\)with\(\barA\ne0\)' in compact(pieces['k8sharing'])
    assert 'projection' in pieces['dependencies']
    assert all(r'\ref{'+key+'}' in pieces['dependencies'] for key in ('lem:projection','th:finite-tag'))
    assert all(r'\ref{'+key+'}' in data for key in ('sec:heights','sec:four-proof','sec:height-proof','sec:lower','sec:extraction','th:moving','th:rh'))
    assert r'\ref{fig:dependencies}' in pieces['proof-structure']
    dag=compact(pieces['dependencies'])
    assert r'Y_U<Y_*+4n' in dag and r'Y_U>Y_*+13n' in dag
    assert r'forevery\(U\)' in dag
    assert r'forsome\(U\)' in dag
    local=compact(pieces['local'])
    search=compact(pieces['search'])
    assert r'A_N=\max_tM_t2^{-t}' in local
    assert r'A_N\le\sum_tM_t2^{-t}=(1+1/2+1/8)^N\le(3N+1)A_N' in local
    assert r'\log(13/8)' in local
    assert max(prices.values())<=F(13,8)**2<=(3*2+1)*max(prices.values())
    for formula in ('Y_U>Y_*+13n','Y_U<Y_*+4n'):
        assert formula in local,formula
    assert '>Y_*+13n' in search and '<Y_*+4n' in search
    assert 'Y_U>Y_*+10n' in compact(pieces['certificate']) and 'Y_U>Y_*+10n' not in search
    assert '16n-1-3n/4' in search and '3n+1/4+n/4' in search
    for n in (1,2,3,4,10**6):
        assert 16*n-1-F(3*n,4)>13*n>10*n>4*n>3*n+F(1,4)+F(n,4)
    # For the former illustrative choice Y_*=4 and n=1 the two
    # thresholds become 17 and 8. The certificate also gives >14.
    assert 4+13==17>4+10==14 and 4+4==8
    print("Residue classes, ordered diagonal pairs, triangle and strict bounds verified.")

check_coincidences()
check_overview()

# Prime selection is half-open. The ticks show s at positions proportional
# to log s, and the grey widths add to the exceptional logarithmic length.
def check_prime_slide():
    chart = panel("prime-slide")
    bounds = {}
    lo, hi = F(1), F(3,2)
    for p in range(2,19):
        if all(p%d for d in range(2,isqrt(p)+1)):
            a,b = max(lo,F(9,p)),min(hi,F(18,p))
            if a < b:
                bounds[p] = a,b
    cuts = sorted({x for ends in bounds.values() for x in ends})
    assert (cuts[1]-1,cuts[2]-1) == (F(1,17),F(2,7))
    def selected(x):
        return tuple(p for p in bounds if 9 < x*p <= 18)
    inside = [selected((a+b)/2) for a,b in zip(cuts,cuts[1:])]
    assert inside == [(11,13,17),(11,13),(7,11,13),(7,11)]
    assert [selected(t) for t in cuts] == [inside[0], *inside]
    assert 7**3 > 13**2 and 6*169*2 > 12*49*3

    ticks = foreach(r"\x/\s",chart)
    marks = [(F(x),F(y.strip("{}"))) for x,y in (t.split("/",1) for t in ticks.split(","))]
    assert [s for x,s in marks] == cuts
    assert all(abs(float(x)-370*log(s)/log(hi)) < .005 for x,s in marks)
    # The internal mark is a choice of cell, not a new jump in total mass.
    pt = F(12,11)
    x = 370*log(pt)/log(hi)
    assert abs(x - 79.40) < .005 and "(79.40,7)" in chart and r"\(12/11\)" in chart
    assert 11*pt==12 and selected(pt)==selected(pt+F(1,1000))==(11,13)
    assert selected(pt-F(1,1000))==selected(pt)
    data = foreach(r"\l/\r/\y/\p/\g",chart)
    bars = re.findall(r"([\d.]+)/([\d.]+)/([\d.]+)/\{([\d,]+)\}/([\d.]+)",data)
    assert len(bars) == len(inside)
    assert r"\draw[fill=white] (\l,\y) circle" in chart
    assert r"\fill (\r,\y) circle" in chart and r"\fill (0,39) circle" in chart
    assert r"\ifdim\y pt>26pt\fill[midfill] (\l,0) rectangle (\r,4)" in chart
    assert r"(-3,25.3)--(378,25.3)" in chart and r"\log(8/5)" in chart
    # One vertical point represents 1/204 of a mass above baseline 0.346.
    assert abs(204*(log(8/5)-.346)-25.3) < .05
    failed = F(1)
    for i, (left,right,y,ps,g) in enumerate(bars):
        assert (F(left),F(right)) == (marks[i][0],marks[i+1][0])
        primes = tuple(map(int,ps.split(",")))
        assert primes == inside[i]
        mass = sum((p-1)*log(p)/p**2 for p in primes)
        assert abs(float(g)-mass) < .0005
        assert abs(204*(mass-.346)-float(y)) < .05
        assert (float(y)>26) == (mass>log(8/5)) == (i in (0,2))
        if float(y)>26:
            failed *= cuts[i+1]/cuts[i]
    assert failed == F(252,221) and r"\log(252/221)" in pieces["opening"]

check_prime_slide()

# Read the two corrected words, the shaded triangle, the bit at
# position three and the low cut directly from Figure 14.
def check_quotient_picture():
    chart=panel("quotient")
    def data(names):
        return [tuple(map(int,row.split("/"))) for row in foreach(names,chart).split(",")]
    top=data(r"\x/\u/\uz/\ua/\val/\ad/\total/\bit")
    bottom=data(r"\x/\k/\b/\adj/\a/\y/\p/\v")
    assert [row[0] for row in top]==[3,224]==[row[0] for row in bottom]
    columns=data(r"\p/\j")
    assert columns==[(123+18*j,4-j) for j in range(5)]
    for i,(y,x) in enumerate(data(r"\v/\w"),1):
        assert y==174-17*i
        assert [j for p,j in columns if x<=p<=204]==list(range(i-1,-1,-1))
    text=compact(chart)
    for frag in (r"\fill[pale](\w,\v-8.5)rectangle(204,\v+8.5)",
                 r"\draw[accent,linewidth=.8pt](133,71)rectangle(149,89)",
                 r"\draw[graphite,linewidth=.85pt](117,40)--(137,40)",
                 r"at(122,47){\(\mathbf{1}\)}",r"at(132,47){\(\mathbf{\b}\)}",
                 r"at(145,47){\(\mathbf{1}_{2}\)}",r"at(\p,80){\(\mathbf{\digit}\)}",
                 r"at(\p,\y){\(\mathbf{\digit}\)}",r"123/1,141/\bit,159/1,177/1,195/0",
                 r"123/\a,141/\b,159/\d,177/\e,195/0"):
        assert frag in text,frag
    assert [j for p,j in columns if 133<p<149]==[3]
    assert [p for p in (122,132,145) if 117<p<137]==[122,132]
    original=[]
    for (_,u,high,nextbit,term,subtr,A,bit),(_,K,b,C,eightK,y,negC,out) in zip(top,bottom):
        S=(3+(8-u)%32+25)%32
        V=(4+u+15)%32
        assert (K,y)==divmod(-9-V,8) and S==(8*K+y)%32
        assert divmod(S,8)==(K%4,y)
        assert subtr==8+u%8 and C==-4-7-subtr-39==-negC
        assert term==8-u+subtr==16*high+8*nextbit
        assert A==6+8+term==out==(S-C)%32
        assert [A//2**i%2 for i in range(4,-1,-1)]==[1,bit,1,1,0]
        assert eightK==8*K and (eightK+y+negC)%32==out
        assert y==4+2*b+1 and A//2==(4*K+y//2-C//2)%16
        original.append(S)
    assert original==[23,29]
    return original[0]

number=check_quotient_picture()

print("Prime intervals, digits and both price ranges agree.")

# Event at log_2 6, disk test point, and subdivision of the chord.
assert [p for p in [2,3,5,7,11,13] if 3 < p <= 6]==[5]
assert abs(log2(6)-2.5849625)<1e-7
for y in (28.9698825,56.43519):
    assert str(y) in body
    h=4*log(5)/25+(2*log(3)/9 if y>40 else 0)
    assert abs(.75*150*h-y)<1e-6
for a in (1,F(13,8),3):
    assert 16*((a+F(1,4))**2+1-(a+F(1,2))**2)==13-8*a
assert F(1,4)/F(3,4)==F(1,3) and F(3,4)-F(1,4)==F(1,2)

# Two new pairings of eight sites, path partition, and signed counts.
weight=lambda d:d*(8-d)
assert [weight(i)+weight(j) for i,j in [(4,5),(1,2),(6,3)]]==[31,19,27]
assert 16*F(2)**(-12)==F(1,256)
def loads(ns):
    return [2*((i>0)+(i+1<len(ns)))+s for i,s in enumerate(ns)]
assert [loads(ns) for ns in ([1]*7,[3,2,2],[7])]==[[3,5,5,5,5,5,3],[5,6,4],[7]]
signed=[F(2)**(-10)*z for z in (256,-256,1)]
assert sum(map(abs,signed))==F(513,1024) and sum(signed)==F(1,1024)
capped=[(a,b) for a in range(3) for b in range(3-a) if 1+2*a+b<=4]
B=sum(F(-1,2)**b for a,b in capped)
assert len(capped)==5 and (2,0) not in capped and (B,B+1)==(F(5,4),F(9,4))
# Support thresholds and the gap on the two neighbouring intervals.
h=lambda u:5*max(0,2-u,u-3)
assert [h(F(x)) for x in ('1.8','1.82','1.85','2','3','3.15','3.2')]==[
    1,F(9,10),F(3,4),0,0,F(3,4),1]
assert [max(0,12-L) for L in (6,18)]==[6,0]
fork=panel("fork")
assert "(72,-26)--(144,52)--(72,78)" in fork
assert (F(-26,26),F(78,26),F(52,2*26)) == (-1,3,1)
assert "(75,49)--(105,35)" in fork and "(90,42)circle" in fork
for x,y in [(75,49),(90,42),(105,35)]:
    slope,share=F(x,45)-1,F(y,84)
    assert share==(3-slope)/4 and slope==-share+3*(1-share)
    assert abs(share-F(1,2)) == (0 if x==90 else F(1,12))
assert r"5/12\le s_x/s_w\le7/12" in fork

# The two nearest grid points are half a step from the midpoint.
window=panel("windows")
chi,t=F(1,8),F(25,16)
assert t-chi/2==F(3,2) and t+chi/2==F(13,8)
assert (t-chi/2)/(2*t)==F(12,25)==F(1,2)-F(1,50)
assert (t-3*chi/2,t+3*chi/2)==(F(11,8),F(7,4))
for a in [F(3,2),F(13,8)]:
    assert abs(a-t)==chi/2 and chi*(3*chi/2-abs(a-t))==F(1,64)
assert r"\foreach \x in {72,120}" in window
assert r"\fill[accent](\x,48)" in window and r"\fill[ink](\x,0)" in window
for token in [r"\chi=1/8","t=25/16","C=[3/2,13/8]","s_y=7/4",r"\eta/64","12/25=1/2-1/50"]:
    assert token in pieces["k8increment"]
assert (7*3,2*3)==(8-(-13),4-(-2))
assert [x+y for x,y in zip((147,84,12),(-182,-80,-8))]==[-35,4,4]
print("The arithmetic and geometry examples agree.")

# The finite certificate uses 10, while the displayed comparison uses 13.
assert 3+F(1,2)+F(1,4) < 4 < 10 < 16*F(2,3) < 16*F(3,4) < 16-1-F(1,4)

# The two words and the corresponding bijection of positions.
given = [(int(a),int(b),c) for a,b,c in
         (x.split('/') for x in foreach(r"\a/\b/\style").split(','))]
levels = (105,78,42,15)
left, right = (1,2,2,1),(2,1,1,2)
matched_positions = {levels.index(a):levels.index(b) for a,b,_ in given}
assert [matched_positions[i]+1 for i in range(4)] == [2,4,1,3]
for a,b,c in given:
    i,j = levels.index(a),levels.index(b)
    assert left[i] == right[j] == (1 if c=='kept' else 2)
    assert j//2 == ((i//2)+(left[i]-1))%2

# The full remainder of the cube in the reduced basis, divided by three.
chart=panel('projection')
cells=[tuple(map(int,t.split('/'))) for t in foreach(r'\i/\j/\c',chart).split(',')]
assert len(cells)==9
data={(i,j):c for i,j,c in cells}
assert set(data)==set(product(range(3),repeat=2))
pairs={tuple(map(int,v.split('/'))) for v in foreach(r'\i/\j',chart).split(',')}
assert pairs=={(1,2),(2,1)}
for a in (-3,0,1,2,4):
    b=2-a
    C=Counter({(0,0):1})
    for _ in range(3):
        w=Counter()
        for (i,j),c in C.items():
            w[i,j]+=2*c
            w[(i+1)%3,j]-=c*(a if i==2 else 1)
            w[i,(j+1)%3]-=c*(b if j==2 else 1)
        C=w
    assert all(3*c==C[i,j] for (i,j),c in data.items())
terms=Counter()
for (i,j),x in data.items():
    for (r,t),y in data.items():
        if (i+r)%3==0 and (j+t)%3==0:
            terms[(i+r)//3,(j+t)//3]+=x*y
assert dict(terms)=={(0,0):4,(1,0):-16,(0,1):-16,(1,1):2}
for op in (r'2^2=4',r'2(-4)(2)a=-16a',r'2(-4)(2)b=-16b',r'2(-1)^2ab=2ab'):
    assert op in chart
assert r'C_6(2;a,b)=9(4-16a-16b+2ab)=9(-28-4Y-2Y^2)' in pieces['coefficients']
print('Price bounds, four matched positions and all nine remainder entries checked.')


# Compare q=2 with exact integer endpoints, then test two independent choices.
for j,p,approx,exact in [(0,5,8,10),(1,11,16,22)]:
    a = 4 * 2**j
    assert [n for n in range(a+1,a*3//2+1)
            if all(n%d for d in range(2,isqrt(n)+1))] == [p]
    assert (2*a,2*p) == (approx,exact)
    assert F(1,approx) > F(1,exact)
samples = [sum(x) for x in product((0,1), repeat=2)]
assert samples == [0,1,1,2] and F(sum(samples),4) == 1
assert F(sum((x-1)**2 for x in samples),4) == F(1,2)
update=compact(pieces["mixture"])
for rule in (r'Q(s)\getsQ(s)(1+x_i(s))',
             r'x_i(s)=\lambda\Big(\sum_ja_{ij}g^-_{ij}(s)-g^-_{i,e_i}(s)\Big)',
             r'\lambda(\sum_ja_{ij}S_j-S_{e_i})\le0'):
    assert rule in update, rule
from check_choice import two_mark_example
two_mark_example()

# The two sections of the maximum of three affine functions.
chart = body.split(r"\art{fig:affine-sections}")[1].split(r"\stoppic")[0]
def point(x, y):
    assert int(x) == x and int(y) == y
    return f"({int(x)},{int(y)})"
def plane(x, y):
    return point(52 + 48*x, 22 + 48*y)
x0, y0, xmax = F(4,3), F(3,2), F(7,3)
assert 3*x0-4 == 2*y0-3 == 0 and 3*xmax-4 == 2*3-3
assert plane(0,0)=='(52,22)' and plane(1,0)=='(100,22)' and plane(0,1)=='(52,70)'
arc=plane(1,0)+' arc (0:90:48 and 48)'
assert r'\fill[midfill] ' + plane(0,0)+'--'+arc+'--cycle;' in chart
assert chart.count(arc)==2 and r'\node[below] at(100,20){\(1\)};' in chart
assert r'2aL\le\min_i(-A_i(0))' in pieces['profiles']
assert r'h=\max(0,2P_2-3,3P_1-4)' in chart
for x,y in ((-1,0),(0,-1),(1,0),(0,1),(F(3,5),F(4,5))):
    assert x*x+y*y==1 and max(0,2*y-3,3*x-4)==0
assert 2*F(1,2)*3==min(3,4)
assert "--".join([plane(0,y0),plane(x0,y0),plane(xmax,3)]) in chart
assert plane(x0,0)+"--"+plane(x0,y0) in chart
assert plane(x0,y0)+"--"+plane(x0,3) in chart
assert foreach(r"\z/\yy", chart) == "1/70,2/118"
assert foreach(r"\a/\y", chart) == "1/22,2/108"
for y, base in [(1,22),(2,108)]:
    floor = max(0, 2*y-3)
    x1 = F(4+floor,3)
    assert x1 == (x0 if y==1 else F(5,3))
    def section(x):
        return point(245 + 72*x, base + 18*max(floor,3*x-4))
    assert "--".join([section(0),section(x1),section(xmax)]) in chart
    assert section(x0)+" circle" in chart
    assert f"{y}/{22+48*y}" in chart
    # Difference of the right and left slopes at the same abscissa.
    e = F(1,12)
    jump = (max(floor, 3*(x0+e)-4) + max(floor, 3*(x0-e)-4) - 2*floor)/e
    assert jump == (3 if y==1 else 0)
print("Verified the three regions and both slopes at 4/3.")

# Proposition 54. The two expressions for a residue agree on opposite rays.
for token in (r'v\in K\vee L',r'\sum_{w\in G}e_w',
              r'(|p-v|+|v-r|)\log|G|=|p-r|\log|G|',r'(x+y)-y'):
    assert compact(token) in compact(pieces["k8layout"]),token
for token in (r'K\subseteqK_i\veeK_j',r'P(t)=v+tv^\perp',
              r'p_i\cdotv+t(p_i\cdotv^\perp)\ge|v|^2',
              r'u_+^{\rmnew}-u_+^{\rmold}=u_-^{\rmold}-u_-^{\rmnew}'):
    assert token in compact(pieces["copy-criterion"]),token
# Check all translations, including the four values in the reading guide.
for modulus in (2, 3, 4, 6, 8):
    for x,y,a in product(range(modulus),repeat=3):
        z=(x+y)%modulus
        b=(z-a)%modulus
        last=[]
        for w in range(modulus):
            l,r=(w+x)%modulus,(w+a)%modulus
            v=(l+y)%modulus
            assert v==(r+b)%modulus and (v-w)%modulus==z
            last.append(v)
            if (modulus,x,y,a,w)==(8,5,6,1,7):
                assert (z,b,l,r,v)==(3,2,4,0,2)
        assert sorted(last)==list(range(modulus))
print("Both rays give the same translated residue. Each translation permutes the full alphabet.")
choices = [number%2+2*i for i in range(4)]
assert choices==[1,3,5,7]
for j,expected in [(1,[3,7]),(2,[7])]:
    bit = number//(2**j)%2
    choices = [v for v in choices if v//(2**j)%2 == bit]
    assert bit==1 and choices==expected
assert number//8*8+choices[0]==23
layout=compact(pieces['k8layout'])
local=compact(pieces['local'])
for token in (r'Z_\Sigma=-9',r"N=5",r"S=23",r"S'=0",r"C_\Sigma=-4-7-13-39=-63",
              r'U_3^-=1',r'C_3=-15',r"A_3=6+8=14",r"S=29",r"S'=26",
              r"\rho_3=(1+2-d_3)\bmod2"):
    assert token in layout,token
assert r"\ref{sec:k8-digit}" in local
# For every change of the third share the output may wrap, while
# the earlier terms stay fixed and the correction changes with the split.
outs=set()
for b in range(32):
    a=(8-b)%32
    S=(2+1+a+25)%32
    V=(1+3+b+15)%32
    K,y=divmod(-9-V,8)
    assert S==(8*K+y)%32 and y==S%8
    assert (S+V)%32==(-9)%32
    assert S==8*(K%4)+2*((y//2)%4)+y%2
    P4=(3+a)%16
    assert (P4+8+b%8)%16==3+8*((2-b//8)%2)
    C=-4-7-8-b%8-39
    A=14+8*(2-b//8)
    assert A%32==(S-C)%32
    assert A//8%2==(1+2-b//8)%2
    assert (4*K+y//2-C//2)%16==A//2%16
    outs.add(y)
assert outs==set(range(8))

def ratio(x):
    return max(0,2*x-1)

assert [ratio(x) for x in (F(1,20),F(1,2),F(3,4),1)] == [0,0,F(1,2),1]

# Examples in the vertical permutation argument, including the equality
# test which turns the array A_n^+ into Z_n.
def check_vertical_words():
    diagram = pieces["permutations"]
    assert r"V=(0,1)" in diagram and r"Q=(0,100)" in diagram
    # The increment from AB to ABV is sqrt(300^2+1)-300. Square the
    # positive endpoints to check its strict rational upper bound.
    assert F(300)**2 + 1 < (F(300) + F(1,600))**2
    assert r"\sqrt{300^2+1}-300<1/600" in compact(diagram)
    assert r"\log(n!)/600" in compact(diagram)
    assert 600*F(".85") == 510
    assert r"\log_2n>600\cdot0.85=510" in compact(diagram)
    # A fixed word can be sent directly. For a variable word the shared
    # key is a permutation. Check all positions in the two descriptions.
    for size in range(1,6):
        for pi in permutations(range(size)):
            for code in range(1<<size):
                bits = [(code>>j)&1 for j in range(size)]
                result = [None]*size
                for j, dst in enumerate(pi):
                    result[dst] = bits[j]
                assert result == [bits[pi.index(j)] for j in range(size)]
    H,T = 100,10
    pair = 2*H-F(3,2*T)
    assert pair == F("199.85") and pair-(H-1)-H == F(".85")
    assert "remaining distance of 99" in diagram and r"(199.85-99-100)n\log q" in diagram
    assert r"0.85n\logq" in compact(pieces["permutations"])
    chart = panel("vertical-words")
    assert foreach(r"\x/\panelName", chart) == "0/A_n^+,233/Z_n"
    assert foreach(r"\v/\n", chart) == "49/O,126/Q"
    for x,y,record in [(89,126,"Y"), (89,49,r"(Y,\pi)"),
                       (89,76,r"\pi Y"), (322,49,r"\pi"), (322,126,r"(Y,\pi Y)")]:
        assert f"at({x},{y})" + r"{\(" + record + r"\)}" in chart
    for n in (1,2,3):
        words = list(product(range(2), repeat=n))
        kept = 0
        for perm in permutations(range(n)):
            for word in words:
                image = [None]*n
                for i,j in enumerate(perm):
                    image[j] = word[i]
                matched = [w for w in words if w == tuple(image)]
                assert len(matched) == 1
                assert all(matched[0][perm[i]] == word[i] for i in range(n))
                kept += len(matched)
        assert kept == 2**n * factorial(n)
    # The input uses all symmetric matrices. The picture restricts
    # attention to two blocks on either side in characteristic two.
    pair = "".join(panel("commute").split())
    for item in (r"(F\tau_jN_iE)_{st}",r"(FN_i\tau_jE)_{st}",r"\mathbf1_{i=j}\mathbf1_{s=t}",
                 r"A\,(s)",r"B\,(t)",r"P\,(j)",r"Q\,(i)",r"\tau_j^{\mathsft}",
                 r"(64,18)--(28,65)",r"(64,18)--(100,65)",
                 r"(28,65)--(100,65)",r"(64,18)--(64,98)"):
        assert item in pair,item
    tie = panel("wiretie")
    assert r"R'=Q_i-R" in tie
    assert foreach(r"\y/\leftName/\rightName",tie) == "91/{0}/{Q_1},28/{I_2}/{Q_2}"
    entries = foreach(r"\x/\y/\i",tie)
    letters = {(int(x),int(y)):int(i) for x,y,i in
               (row.split("/") for row in entries.split(","))}
    assert tuple(letters[62,y] for y in levels) == left
    assert tuple(letters[368,y] for y in levels) == right
    for i,j in matched_positions.items():
        A = (i//2,)*2
        Ap = ((1,0),(0,1))[j//2]
        assert tuple((x+y)%2 for x,y in zip(A,Ap)) == ((1,0),(0,1))[left[i]-1]


def check_power_grid():
    chart = panel("power-grids")
    left, right = chart.split(r"\begin{scope}[shift={(358,0)}]")
    assert r"\begin{scope}[shift={(70,0)}]" in left
    for diagram in (left,right):
        assert r"\foreach \a in {-2,...,2}" in diagram
        assert r"\foreach \b in {-2,...,2}" in diagram
    for item in (r"({27*\a},{27*\b})",r"(54,27) circle(3.3pt)",
                 r"\((a,b)=(2,1)\)",r"\(r=a+b\)",r"\(s=a-b\)",
                 r"\(3x+y\)",r"\(5\delta/2=10\delta/4\)"):
        assert item in left, item
    for item in (r"\foreach \i in {-4,...,4}",r"\foreach \j in {-4,...,4}",
                 r"({14*\i},{14*\j})",r"({14*\a+14*\b},{14*\a-14*\b})",
                 r"({14*\i-28},{14*\i+28})--({14*\i+28},{14*\i-28})",
                 r"({14*\i-28},{-28-14*\i})--({14*\i+28},{28-14*\i})",
                 r"(42,14) circle(3.3pt)",r"\((r,s)=(3,1)\)"):
        assert item in right, item
    image = {(a+b,a-b) for a,b in product(range(-2,3),repeat=2)}
    large = set(product(range(-4,5),repeat=2))
    diamond = {(r,s) for r,s in large if abs(r)+abs(s)<=4}
    assert len(image)==25 and image=={(r,s) for r,s in diamond if (r-s)%2==0}
    assert len(diamond-image)==16 and len(large-diamond)==40
    def path(diagram,scale):
        edges = [tuple(map(int,row)) for row in re.findall(
            r"\\draw\[pathstep\] \((-?\d+),(-?\d+)\)--\((-?\d+),(-?\d+)\);",diagram)]
        assert len(edges)==3 and all(e[2:]==f[:2] for e,f in zip(edges,edges[1:]))
        assert all(x%scale==0 for row in edges for x in row)
        return [(x//scale,y//scale) for x,y in [edges[0][:2]]+[e[2:] for e in edges]]
    src,dst = path(left,27),path(right,14)
    assert src==[(0,0),(1,0),(2,0),(2,1)] and dst[-1]==(3,1)
    assert dst==[(a+b,a-b) for a,b in src]
    for r,s in image:
        a,b = (r+s)//2,(r-s)//2
        assert abs(r)+abs(s)==2*max(abs(a),abs(b))
        assert F(a*a+b*b,2)==F(r*r+s*s,4)
    assert F(2**2+1,2)==F(3**2+1,4)==F(5,2)
    print("Verified the 25-point image, 56 discarded pairs, both paths and their scores.")


def check_power_widths():
    chart = panel("power-widths")
    def counts(idx):
        s = chart.split("[count=\\" + idx + "] in {")[1].split("}")[0]
        return list(map(int,s.split(",")))
    columns, rows = counts("idx"), counts("j")
    for item in (r"(\idx-.5)/6",r"(\j-.5)/4",r"\ifnum\j>\i",r"\ifnum\j=3",
                 r"\(\mathbf{36}\)",r"y_3=5/8",r"-ln(1-exp(-\x))"):
        assert item in chart,item
    # For x=a/24, use (1-x/64)^64 <= exp(-x) <= (1+x/64)^(-64).
    # The rational enclosures distinguish both sides at every point.
    def bounds(a):
        return (F(1536-a,1536)**64,F(1536,1536+a)**64)
    xs = [bounds(4*i+2) for i in range(24)]
    ys = [bounds(6*j+3) for j in range(12)]
    for i,(xl,xu) in enumerate(xs):
        for j,(yl,yu) in enumerate(ys):
            assert (xl+yl >= 1)==(xu+yu >= 1)==(j<columns[i])==(i<rows[j]),(i,j)
    assert (len(columns),len(rows),sum(columns),sum(rows),rows[2])==(24,12,36,36,5)
    assert xs[0][1]+bounds(72)[1]<1 and ys[0][1]+bounds(96)[1]<1
    # Check the tie convention even though the diagram has no exact tie.
    assert sum(F(2*j-1,8)<=F(5,8) for j in range(1,13))==3
    assert sum(F(2*i-1,12)<=F(5,8) for i in range(1,25))==4
    print("Checked all 288 midpoint comparisons and both totals of 36.")

def check_wire_chain():
    s=compact(pieces["height-proof"])
    assert r"fallsfrom\(2^K\)to\(2\)" in s
    for k in range(1,10):
        assert sum(len(set(t))==1 for t in product((0,1),repeat=k))==2
    assert 3**2*(2**2+1**2)==6**2+3**2==45
    tuples=list(product((0,1),repeat=3))
    assert len(tuples)==8 and [(a,c) for a,b,c in tuples if a==b==c]==[(0,0),(1,1)]

def check_short_interval():
    chart=panel("short-interval")
    A,B=F(9,7)/12,F(18,13)/12
    S=(A+B)/2
    K=(S-(B-A)/128,S+(B-A)/128)
    assert (A,B,S)==(F(3,28),F(3,26),F(81,728))
    assert [21+384*(v-A)/(B-A) for v in K]==[210,216]
    assert '(210,104)rectangle(216,114)' in chart
    assert '(21,109)--(405,109)' in chart and '(.75,24)--(1.5,24)' in chart
    assert r'5x=S\in K_S' in chart and r'43x=3483/3640\in L' in chart
    assert '{81/728}' in chart and '{43*81/3640}' in chart
    x=S/5
    assert K[0]<5*x==S<K[1] and F(3,4)<43*x==F(3483,3640)<1
    assert [(p*A,p*B) for p in (7,11,13)]==[(F(3,4),F(21,26)),(F(33,28),F(33,26)),(F(39,28),F(3,2))]
    assert all(all(p%d for d in range(2,isqrt(p)+1)) for p in (5,7,11,13,43))
    assert r'[3/4,21/26]&[33/28,33/26]&[39/28,3/2]' in pieces["k8sensors"]

def check_joined_ports():
    graph=compact(panel('joined-ports'))
    assert "40/C,104/B,168/A,262/A,326/B,390/C" in graph
    for x in (40,104,168):
        assert x+222 in (262,326,390)
    # Contract the two paths. Check all face walks under both orders of gluing.
    def cycles(pairs,k):
        mate=list(range(6))
        for j,t in enumerate(pairs[:k]):
            mate[j]=3+t
            mate[3+t]=j
        def step(i):return 3*(mate[i]//3)+(mate[i]+1)%3
        seen=set()
        answer=[]
        for i in range(6):
            if i in seen:continue
            cur=[]
            while i not in seen:
                cur.append(i)
                seen.add(i)
                i=step(i)
            answer.append(cur)
        return answer
    rev,forward=[2,1,0],[0,1,2]
    assert [len(cycles(rev,j)) for j in (1,2,3)]==[1,2,3]
    assert [len(cycles(forward,j)) for j in (1,2,3)]==[1,2,1]
    assert cycles(rev,3)==[[0,3],[1,5],[2,4]]
    assert cycles(forward,3)==[[0,4,2,3,1,5]]
    names=['A','B','C',"A'","B'","C'"]
    for pairing in (rev,forward):
        for cycle in cycles(pairing,3):
            assert '('+r'\,'.join(names[x] for x in cycle)+')' in graph

check_short_interval()
check_joined_ports()
check_vertical_words()
check_power_grid()
check_power_widths()
check_wire_chain()
print("Checked the vertical word transfer, grid calculations and three-bit contraction.")


# Test the signed counts in the new crossing example, including the row
# removed by each equality and the orientation of the linear form.
def check_crossing_forms():
    chart = panel("binaryband")
    words = [s.split("/")[1] for s in foreach(r"\x/\word",chart).split(",")]
    assert words == ["0000","0101","0001"]
    left_rows = foreach(r"\y/\name/\a/\b/\c",chart)
    x,y,g = [list(map(int,s.split("/")[2:])) for s in left_rows.split(",")]
    assert g == [a-b for a,b in zip(x,y)] == [-1,1,1]
    right_rows = foreach(r"\y/\name/\v/\a/\b",chart)
    rows = re.findall(r"\d+/\{(\w+)\}/\{\(([-,\d]+)\)\}/(\d+)/(\d+)",right_rows)
    assert [row[0] for row in rows] == ["Q_1","Q_2","X_1"]
    # The full four-bit example and both signed rank-one side tables.
    A = ["0000","0101","1010","1111"]
    flip = lambda w: w[:2]+str(1-int(w[2]))+w[3]
    B = list(map(flip,A))
    for L in [A,B]:
        assert r"\{"+",".join(L)+r"\}" in body
        for j in range(4):
            assert sorted(w[j]+w[(j+1)%4] for w in L)==["00","01","10","11"]
    assert r"Q_1(t)=1-t_1" in body and r"Q_2(t)=(2t_1-1)t_3" in body
    def read(w):
        a,b,c,d = map(int,w)
        entries=1-b,(2*b-1)*d,int(a==c and b==d)
        assert sum(entries[:2])==int(b==d)
        return entries
    for letters in product("01",repeat=4):read(letters)
    assert [sum(read(w)[2] for w in L) for L in (A,B)]==[4,0]
    def counts(L):
        return [tuple(sum(i*j for i,j in zip(row,v)) for row in (x,y,g))
                for v in zip(*map(read,L))]
    for (name,values,a,b),k,results in zip(rows,range(3),counts(words)):
        v = list(map(int,values.split(",")))
        assert v == [read(w)[k] for w in words]
        X,Y,G = results
        assert (X,Y)==(int(a),int(b)) and X-Y==G==0
    assert [Y for X,Y,G in counts(words)]==[6,2,8]
    assert r"at(404,\y){\(0\)}" in chart
    changed=words.copy()
    changed[1]=flip(words[1])
    last=[s.split("/")[1] for s in foreach(r"\x/\tuple",chart).split(",")]
    assert changed==last and words[1][2]!=changed[1][2]
    assert r"(83,-28) rectangle (111,-12)" in chart
    assert r"(83,64) rectangle (111,80)" in chart
    assert counts(changed)==[(6,6,0),(2,2,0),(4,5,-1)]
    for xloc,label in [(264,"(1,0,0)"),(336,"(4,5)"),(404,"-1")]:
        assert fr"at ({xloc},-20) {{\({label}\)}};" in chart
    assert [counts(changed)[2][0],counts(changed)[2][1]]==[4,5]

    # The same two rows first as complete numerators and then as signed binary digits.
    line=panel('exponentrange')
    entries=foreach(r'\y/\den/\narrow/\wide/\val',line).replace('{','').replace('}','')
    rows=[]
    for entry in entries.split(','):
        fields=entry.split('/')
        y,d,n,w=map(int,fields[:4])
        result=F('/'.join(fields[4:]))
        assert result==F(n+w,d)
        rows.append((d,n,w,result))
    assert [(d,n,w) for d,n,w,x in rows]==[(1,-2,8),(2,-1,0),(4,-1,0),(8,-1,-1)]
    assert sum(x for _,_,_,x in rows)==5
    assert 8*5==23*(-1)+64-1
    clip=panel('clip')
    fields=foreach(r'\x/\y/\z',clip).replace('{','').replace('}','')
    cells={(int(a),int(b)):F(z) for a,b,z in (s.split('/',2) for s in fields.split(','))}
    cols=((110,8),(176,-2),(254,F(-1,2)))
    assert cells=={(x,y):c*r/F(4) for x,c in cols for y,r in ((62,8),(30,-2))}
    assert sum(cells.values())==F(33,4)
    assert sorted(v for v in cells.values() if not v%2)==[-4,-4,16]
    marked={tuple(map(int,a.split('/'))) for a in foreach(r'\x/\y',clip).split(',')}
    assert marked=={k for k,v in cells.items() if not v%2}
    assert sum(v for v in cells.values() if v%2)==F(1,4)
    assert r'(\x-14,\y-10) rectangle (\x+14,\y+10)' in clip
    assert r'\(ab/4\)' in clip and r'\(33/4\)' in clip and r'\(1/4\)' in clip


def check_integer_row_drawings():
    cells=panel("digit-grid")
    # Top boxes give coefficients of F(T+2). Route each one to
    # c_(n-1) and c_n through the indicated endpoint, summing at targets.
    shown=compact(cells)
    for token in (r'm=2,\K=3,\r=5,\A=1',r'c_1=0',r'c_{\a}=\value',
                  r'38+85*(\a-1)',r'38+85*(\n-2)',r'at({\leftx+42.5},108)',
                  r'\draw[linetwo]({\leftx+36},95)--({\leftx+7},47)',
                  r'\draw[lineone]({\leftx+49},95)--({\leftx+78},47)',
                  r'\(\nA\)',r'\(1\)',r'T^{\n}\colon\\coef',
                  r'node[used]',r'fill=accent!12',r'\(F(T+2)\)',
                  r'\draw[graytext,dashed,->](137,95)--(47,47)',
                  r'Omitted',r'120TU^2'):
        assert token in shown,token
    m,A=2,1
    K,r=2*m-1,4*m-3
    def entries(names):
        return [tuple(map(int,term.split('/'))) for term in foreach(names,cells).split(',')]
    upper=entries(r'\n/\coef')
    lower=entries(r'\a/\value')
    # Direct expansion of (T+2)^a (-T)^(r-a) in the binomial sum.
    fx=[sum(comb(r,a)*comb(a,r-n)*2**(r-n)*(-1)**(r-a)
            for a in range(K,r+1)) for n in range(r+1)]
    assert fx[:K]==[32,0,0] and upper==list(enumerate(fx[K:],K))
    assert [n for n,_ in lower]==list(range(m,r+1))
    positions={38+85*(a-1):0 for a,_ in lower}
    for n,v in upper:
        left=38+85*(n-2)
        centre=left+F(85,2)
        assert centre-33<left+36<left+49<centre+33
        assert left-29<left+7<left+29 and left+85-29<left+78<left+85+29
        positions[left]+=n*A*v
        positions[left+85]+=v
        assert (centre-33<137<centre+33)==(n==K)
    assert list(positions.values())==[v for _,v in lower]
    assert 38-29<47<38+29 and comb(3,2)*A**2*fx[3]==120
    assert lower[1]==(3,160) and fx[3]+4*fx[4]==160
    # Confirm by extracting the constant and linear coefficients of
    # D((T+U)^n) through evaluations at 0,...,n, including A=0.
    for G,A,x,y in product((2,4,8),range(3),(0,1),(0,1)):
        L=G*x+A
        s=[y,0,0,3,0,0]
        translated=[sum(comb(n,a)*(-L)**(n-a)*s[a] for a in range(n+1))
                    for n in range(r+1)]
        for n in range(K,r+1):
            values=[sum(comb(n,a)*(u-L)**(n-a)*s[a] for a in range(n+1))
                    for u in range(n+1)]
            derivative=sum(F((-1)**(u+1)*comb(n,u),u)*(values[u]-values[0])
                           for u in range(1,n+1))
            assert derivative==n*translated[n-1]
            assert values[0]+A*derivative==translated[n]+n*A*translated[n-1]
    chart=panel("support-read")
    # At left NR crosses both bases, with the two middle records in the disk.
    left,right=chart.split(r"\begin{scope}[shift={(229,0)}]",1)
    assert r"\draw[graphite,thick](17,3)--(17,135) (193,3)--(193,135);" in left
    assert r"\draw[graytext,densely dashed](105,69)circle(33pt)" in left
    assert r"\draw[graphite](17,82)--(193,82)" in left
    assert r"\draw[accent,line width=1.7pt](90,82)--(120,82)" in left
    sites = []
    for x,name in ((17,'p_i'),(90,'Y_i'),(120,'B_i'),(193,'q_i')):
        assert any('('+str(x)+',82)circle' in line and r'\('+name+r'\)' in line
                   for line in left.splitlines())
        sites.append((x-105,82-69))
    (a,b),(n,t),(r0,u),(d,e)=sites
    assert a < n < r0 < d and b==t==u==e and abs(t)<2*33
    assert max(n*n,r0*r0)+t*t<33**2<min(a*a,d*d)
    assert r"p_i+Y_i\equiv q_i+B_i\pmod{2\Lambda}" in left
    chart=right
    # Recover the sites in the displayed D,R basis, 20 pt per unit.
    marks = [tuple(map(int,p.split('/'))) for p in foreach(r'\x/\y',chart).split(',')]
    O,R,Na,Nb=marks
    assert O==(20,108)
    D=tuple(map(int,re.search(r'\\fill\[accent\]\((\d+),(\d+)\)circle\(2\.4pt\)',chart).groups()))
    def basis(p):
        return tuple(F(x-y,20) for x,y in zip(p,O))
    assert basis(D)==(1,0) and basis(R)==(0,1)
    assert basis(Na)==(7,-4) and basis(Nb)==(8,-4)
    for label,site in (('accent',Na),('graphite',Nb)):
        line=chart.split(r'\draw['+label+',thick]',1)[1].split(';',1)[0]
        assert [tuple(map(int,p)) for p in re.findall(r'\((\d+),(\d+)\)',line)]==[O,R,site]
    theta,final=F(3,2),F(15,8)

    assert r"7D=N_\alpha+4R" in chart and r"8D=N_\beta+4R" in chart
    for lam,site in ((final-1,Na),(F(1),Nb)):
        delta=final-theta
        assert basis(site)==(3*lam/delta,-theta/delta)
        u,v=delta/(3*lam),theta/(3*lam)
        assert u+v<1 and tuple(u*x+v*y for x,y in zip(basis(site),basis(R)))==basis(D)
    shaded=chart.split(r'\fill[accent!18]',1)[1].split(';',1)[0]
    assert shaded.startswith('(20,108)--(20,128)--')
    tip=tuple(F(q) for q in re.findall(r'\{(\d+/\d+)\}',shaded))
    # Intersection of R--N_alpha and O--N_beta.
    assert tip==tuple((x+2*y)/F(3) for x,y in zip(R,Na))
    assert tip==tuple((5*x+7*y)/F(12) for x,y in zip(O,Nb))
    # Check both projected support comparisons independently.
    for ell in (F(1,3),F(1),F(7,2)):
        for B in (4,8):
            rho,chi=F(1,B**10),F(1,B**12)
            final=1/(F(1,2)+2*chi)
            assert 2-final==8*chi/(1+4*chi)<=rho
            delta=(final-(1+rho))/r
            assert 1-2*rho<=r*delta<1
            for n in range(1,r+1):
                previous=1+rho+(n-1)*delta
                current=previous+delta
                for lam in ((F(1),final-1) if n==r else (F(1),)):
                    for x in (F(i,8) for i in range(-8,18)):
                        s=ell*(previous+delta*x)/lam
                        g=max(0,3*(lam*s-previous*ell)/delta)
                        psi=3*ell
                        assert g/psi==max(0,x) and max(g,psi)/psi==max(1,x)
                        assert (x<=1)==(lam*s<=current*ell)==(psi>=g)
                        assert (x>=1)==(lam*s>=current*ell)==(g>=psi)
    # In the early example take two readings using the very same B2.
    p1,Y1,q1=4*4,-4,4
    assert p1+Y1==12 and (p1+Y1)%8==q1%8==4
    Y2,B2=1-2*4,q1
    upper,lower=(13+Y2)%8,(4+Y2)%8
    assert upper==(2+B2)%8==6 and lower==(-7+B2)%8==5 and (upper-lower)%8==1
    caption=body.split(r'\art{fig:support-read}',1)[1].split(r'\stoppic}')[1].split('\n\n',1)[0]
    for text in [r'\theta_{r-1}=3/2',r'\theta_r=15/8',r'\eqref{eq:extra-bit}',
                 r'the thick segment',r'circle of radius \(Z\)']:
        assert text in caption
    grid=body.split(r'\art{fig:digit-grid}',1)[1].split(r'\stoppic}',1)[1].split('\n\n',1)[0]
    for token in (r'\ref{ex:two-rows}',r'c_3=40+4\cdot30=160',r'40(T+U)^3',
                  r'a\gem',r'120TU^2',r'solidarrows',r'dashedarrow'):
        assert token in compact(grid),token


def check_digit_pieces():
    check_integer_row_drawings()
    # Retain the two-value case, then extend it to all three inputs.
    values=[int(s.split('/')[1]) for s in foreach(r'\j/\t',panel('maplabels')).split(',')]
    assert values==[5,7,11]
    for i,y in enumerate(values[:2]):
        bit=(y-y*y)//2%2
        assert format(y,"03b")==f"1{bit}1" and (1-bit,bit)==(int(y==5),int(y==7))
    for y in values:
        r=(y-1)//2
        b=(r-r*r)//2
        assert ((1-r)%2,(r+b-1)%2,(1-b)%2)==tuple(int(y==z) for z in values)
    for y in range(64):
        u,a=divmod(y,2)
        assert (y-y*y)//2==u-2*a*u-2*u*u and (y-y*y)//2%2==u%2
    # The generic coefficient rule is in the text. Keep the former
    # three numerical values here as regression cases.
    assert r'\binomdey^{d-e}' in compact(pieces['local'])
    assert r'\binomndz^{n-d}' in compact(pieces['k8sectors'])
    for y,coefficient in zip(values,(75,147,363)):
        assert comb(3,2)*y**2==coefficient and coefficient%3==0 and y%3!=0
    print("Signed coefficients, the digit split, reading supports and the outline agree.")

check_crossing_forms()
check_digit_pieces()

# The graph uses x=200(s-9/2). The vertical scale is 512.
def check_adjusted_profiles():
    chart=panel("facet")
    assert r"(0,32)--(200,-32)" in chart and r"(0,40)--(200,-24)" in chart
    assert "rectangle(125,42)" in chart and "(100,-30)" in chart
    f=lambda x:x-3
    g=lambda x:9-x
    for i in range(201):
        s=F(9,2)+F(i,200)
        gap=(5-s)/8
        for u in (F(0),F(1,64)):
            d=gap+u
            assert 512*d == (32 if not u else 40)-F(64*i,200)
            assert (d>=0)==(i<=(100 if not u else 125))
    for i in range(0,401):
        s=F(i,32)
        for a,b in product((F(0),F(1,128),F(1,64)), repeat=2):
            rise=f(s)+max((5-s)/8+a,b)
            fall=g(s)+b
            assert max(0,rise-fall)==max(0,f(s)-g(s))
            drop=F(1,128)
            assert min(rise,fall-drop)<=min(rise,fall)
            excess=max(0,rise-(fall-drop))-max(0,rise-fall)
            assert 0<=excess<=drop*(s>3)


def check_row_drop():
    # Recompute the row sensitivity in the original x coordinates.
    chart=panel("facet")
    line=r"(0,0)--(72,0)--(108,60)--(178,60)"
    assert line in chart and r"(2s-12)_+-(2s-25/2)_+" in body
    for pos in range(179):
        x=F(11,2)+F(pos,144)
        f=x-3
        g=9-x
        rise=max(0,f-g)-max(0,f-F(1,2)-g)
        assert 120*rise==min(60,max(0,F(60,36)*(pos-72)))

def check_output_layers():
    """Check both weights on each drawn edge, then expand the selected column."""
    chart=panel('output-layers')
    text=compact(pieces['k8extraction'])
    data=re.findall(r'(\d+)/(\d+)/\{(X_\d(?:\^\d)?)\}/\{(Y_\d(?:\^\d)?)\}',chart)
    actual=[(int(a),int(b),x,y) for a,b,x,y in data]
    assert actual==[(2,3,'X_1','Y_1'),(4,6,'X_1^2','Y_1^2'),(6,8,'X_2','Y_2')]
    assert actual[1][1]==actual[2][0] and actual[1][1]<actual[2][1]
    assert r'60+36*\a' in chart and r'60+36*\b' in chart
    mark=60+36*actual[2][0]
    assert f'({mark},32)--({mark},10)' in chart
    assert r'X_1(X_1+X_1^2)(X_1^2+X_2)' in text
    assert r'2+4+6=12' in text and r'zY_1^3' in text
    cols={(1,0)}
    for group in [[(1,0),(2,0)],[(2,0),(0,1)]]:
        tmp=set()
        for (a,b) in cols:
            for (c,d) in group:
                tmp.symmetric_difference_update({(a+c,b+d)})
        cols=tmp
    assert max(2*a+6*b for a,b in cols)==12
    from math import comb
    for z in range(2):
        for i in range(4):
            for j in range(2):
                if 3*i+8*j<=9:
                    coeff=sum(comb(a,i)*comb(b,j)*z**(a-i+b-j)
                              for a,b in cols if a>=i and b>=j)%2
                    assert coeff==z*(i==3 and j==0)
    print("Paired powers, input weight 12 and coefficient of weight 9 verified.")

def check_cycle():
    from check_reports import verify_drawings
    verify_drawings(pieces['gap-recut'],pieces['gap-diagonal'])

check_cycle()

def check_phase_selection():
    chart = panel("phases")
    from math import prod
    # Bound p^((p-1)/p²) by adjacent rationals without constructing
    # the much larger common period for the four-prime rows.
    primes=[2,3,5,7,11,13,17,19,23]
    def bracket(p):
        D=10000
        a,b=D,2*D
        t=p**(p-1)*D**(p*p)
        while a+1<b:
            m=(a+b)//2
            if m**(p*p)<=t:a=m
            else:b=m
        assert a**(p*p)<=t<b**(p*p)
        return F(a,D),F(b,D)
    bounds={p:bracket(p) for p in primes}
    def failed(row):
        lo,hi=[prod(bounds[p][j] for p in row) for j in (0,1)]
        assert hi<=F(8,5) or lo>F(8,5)
        return lo>F(8,5)
    A=((12,18),(9,12))
    B=((6,9),(18,24))
    def active(row,x):
        return tuple(p for p in primes if any(a<p*x<=b for a,b in row))
    marks=sorted({F(1),F(3,2)}|{F(n,p) for pair in A+B for n in pair for p in primes if 2*p<=2*n<=3*p})
    good=[x for x in marks if all(not failed(active(row,x)) for row in (A,B))]
    assert good==[F(3,2)] and [active(s,good[0]) for s in (A,B)]==[(7,11),(5,13)]
    bars=[]
    for y,row,target in [(80,A,F(252,221)),(50,B,F(208,161))]:
        parts=[]
        assert failed(active(row,1))
        for a,b in zip(marks,marks[1:]):
            assert active(row,(a+b)/2)==active(row,b)
            if failed(active(row,b)):
                if parts and parts[-1][1]==a: a=parts.pop()[0]
                parts.append((a,b))
        assert prod(b/a for a,b in parts)==target
        bars.extend((y,a,b) for a,b in parts)
    assert F(252,221)*F(208,161)==F(576,391)<F(3,2)
    def px(x):return round(346*log(x)/log(1.5),2)
    data=[tuple(map(float,z.split('/'))) for z in foreach(r"\y/\l/\r",chart).split(',')]
    assert data==[(y,px(a),px(b)) for y,a,b in bars]
    for x in {z for _,a,b in bars for z in (a,b) if z!=1}:
        assert f"{px(x):.2f}/{{{x}}}" in chart
    assert bars[-1][2]==F(24,17) and '(294.27,12)--(346,12)' in chart
    assert r"\ifdim\l pt=0pt" in chart and '(346,12)circle' in chart
    assert '(0,-1)' in chart and '(-1,0)' in chart
    assert r'\((24/17)(24/23)=576/391<3/2\)' in body
    assert set(marks)-{a for _,a,b in bars}-{b for _,a,b in bars}=={F(3,2),F(12,11),F(6,5),F(24,19)}
    assert active(B,F(24,17))==(5,13,17) and active(B,F(24,17)+F(1,1000))==(5,13)
    assert F(24,17)*F(24,23)==F(576,391)
    assert r'\(12/11,6/5,24/19\)' in body and r'\((24/17,3/2]\)' in body
    # The two tangency examples in the preceding figure refer to the
    # same complex point and to the same side of the limiting line.
    disk = panel("pitch")
    for a in (1,3):
        assert f"({a+1},0) circle ({22*a+11}pt)" in disk
        inside = (a+F(1,4))**2+1 < (a+F(1,2))**2
        assert inside == (a>F(13,8))
    assert r"(.75,1)circle" in disk


check_adjusted_profiles()
check_row_drop()
check_output_layers()
check_phase_selection()
print("The moving intersection, row loss, tangent disks and the common dilation agree.")
