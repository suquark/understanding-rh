"""Compare coordinates and labels in the loaded figures with exact arithmetic."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from math import comb, factorial, isqrt
import re
from paper_test import body, figures, labelled_pages

def foreach(names, tex=body):
    pat = r"\\foreach\s+" + re.escape(names) + r"\s+in\s*\{([^\n]+?)\}\s*\{"
    matches = re.findall(pat, tex)
    assert len(matches) == 1, (names,matches)
    return matches[0]

pages = labelled_pages()
assert [pages[f] for f in figures] == sorted(pages[f] for f in figures)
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
    for v, needs in [("strip", {"multi", "transfer"}), ("prime", {"lower", "upper"}),
                     ("moment", {"prime", "average"}), ("rh", {"radius"})]:
        assert {u for u in nodes if v in successors[u]} == needs
    refs = re.findall(r"\\(?:eq)?ref\{(th:[^}]+)\}", diagram)
    assert set(refs) == {t for t in marks if t.startswith("th:")}
    assert {t for t, n in Counter(refs).items() if n > 1} == {"th:digit","th:upper"}
    links = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", raw)
    expected = Counter(marks[name]["destination"] for name in links)
    page = marks["fig:dependencies"]["page"]
    assert page == marks["fig:proofmap"]["page"] + 1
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

# A prime appears on the closed interval [9/p,18/p] cut down to [1,3/2].
bounds = {}
for p in range(2,19):
    if all(p%d for d in range(2,isqrt(p)+1)):
        lo,hi = max(1,F(9,p)),min(F(3,2),F(18,p))
        if lo <= hi:
            bounds[p] = lo,hi
cuts = sorted({x for ends in bounds.values() for x in ends})
scale = foreach(r"\z/\zlab")
marks = [(F(x),F(y.strip("{}"))) for x,y in (t.split("/",1) for t in scale.split(","))]
assert [y for x,y in marks] == cuts
assert all(abs(x-y+1)<F(1,10**9) for x,y in marks)
shown = foreach(r"\p/\yy/\aa/\bb")
rows = [(int(p),int(y),F(a)+1,F(b)+1) for p,y,a,b in (t.split("/") for t in shown.split(","))]
assert [p for p,y,a,b in rows] == sorted(bounds)
assert [y for p,y,a,b in rows] == sorted({y for p,y,a,b in rows}, reverse=True)
assert all(abs(a-bounds[p][0])<F(1,10**9) and abs(b-bounds[p][1])<F(1,10**9)
           for p,y,a,b in rows)

def selected(x):
    return tuple(p for p,(a,b) in bounds.items() if a<=x<=b)
inside = [selected((a+b)/2) for a,b in zip(cuts,cuts[1:])]
assert inside == [(11,13,17),(11,13),(7,11,13),(7,11)]
for i,(a,b) in enumerate(zip(cuts,cuts[1:])):
    assert set(inside[i]) <= set(selected(a)) & set(selected(b))
assert 7**3 > 13**2 and 6*169*2 > 12*49*3
assert (cuts[1]-1,cuts[2]-1) == (F(1,17),F(2,7))
assert r"({1/17},18) rectangle ({2/7},115)" in body

# Outer vertices and the four midpoints of the inner parallelogram.
coords = re.findall(r"\\coordinate \(([xyzwABEC])\) at \(([\d.]+),([\d.]+)\)",body)
table = {k:(F(x),F(y)) for k,x,y in coords}
assert len(table) == 8
for mid,ends in zip("AEBC",["xz","zy","yw","wx"]):
    a,b = (table[k] for k in ends)
    assert table[mid] == tuple((u+v)/2 for u,v in zip(a,b))
for l,r,a,b,k in [("B","A","w","x",1),("E","A","y","x",2)]:
    assert all(k*(table[l][i]-table[r][i])==table[a][i]-table[b][i] for i in (0,1))

# Integer labels, both carries and the subtraction of two upper digits.
carry = foreach(r"\a/\b/\d/\y/\v/\u/\r")
seen = []
for row in carry.split(","):
    a,b,d,y,total,u,r = [int(t.strip("{}")) for t in row.split("/")]
    assert a+b+d == total and total+25*u == 34
    assert 3+u == r and total+25*r == 109
    seen.append(u)
assert seen == [1,0,-1]
upper = foreach(r"\name/\level/\blocks/\num")
digits = {name: (int(k),int(n)) for name,y,k,n in (t.split("/") for t in upper.split(","))}
assert digits == {"X":(3,17),"Y":(2,12)}
assert all(divmod(n,5) == (k,2) for k,n in digits.values())
assert (digits["Y"][1]-digits["X"][1])%25 == 5*4 and 27%25==2
assert r"18+9=11+16=27" in body and (18%5,9%5)==(3,4)

# A facet must win the maximum in its own pair, then the minimum across pairs.
data = foreach(r"\str/\interval/\yy/\co")
bands = re.findall(r"([s\d-]+)/\{\[(\d+),(\d+)\]\}/(\d+)/(\w+)",data)
assert [t[0] for t in bands] == ["s-1","2s-3","9-2s","5-s"]
assert [t[4] for t in bands].count("kept") == 1 and bands[1][4] == "kept"
for i in range(0,97):
    s = F(i,16)
    values = [s-1,2*s-3,9-2*s,5-s]
    sides = [max(values[:2]),max(values[2:])]
    h = min(sides)
    for j,(_,left,right,y,colour) in enumerate(bands):
        assert (values[j]==sides[j//2]==h and h>=0) == (int(left)<=s<=int(right))

# At the boundary a weak inequality must count as simultaneous failure.
assert r"(.375,15)--(.5,12)--(.625,15)" in body
assert r"(.333333,16)" in body and r"/0.333333/" in body
assert max(24*F(1,3), 24*(1-F(1,3))) == 16
assert r"(0,24)--(.5,12)--(1,24)" in body
for i in range(97):
    u = F(i,96)
    assert (max(24*u,24*(1-u))<=15) == (F(3,8)<=u<=F(5,8))
print("Prime intervals, midpoint coordinates, digits, active facets and the failure region agree.")

# Event at log_2 6, disk test point, and subdivision of the chord.
from math import log, log2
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
# Support thresholds, slopes and two projections of equal cost.
h=lambda u:5*max(0,2-u,u-3)
assert [h(F(x)) for x in ('1.8','1.82','1.85','2','3','3.15','3.2')]==[
    1,F(9,10),F(3,4),0,0,F(3,4),1]
assert [max(0,12-L) for L in (6,18)]==[6,0]
assert [(2-u)/3 for u in (F(5,6),F(1),F(7,6))]==[F(7,18),F(1,3),F(5,18)]
assert (2-F(7,6))/(2-F(5,6))==F(5,7)
for a,b,t in [(2,F(7,2),3),(1,F(3,2),F(4,3))]:
    z=min(4,max(2,t))
    assert a+2*b==3*t and (a-z)**2+2*(b-z)**2==F(3,2)
assert F(1,5)<F(1,3) and F(2,3)+F(1,10)<1 and F(350)-F(1,10)>100
assert [2*max(0,x-F(1,2)) for x in (F(1,20),F(1,2),1)]==[0,0,1]
print("The arithmetic and geometry examples agree.")

# Intervals on the price scale. Compute the logarithms by enclosing
# 2 atanh((x-1)/(x+1)). Range reduction keeps the terms small.
def log_interval(x):
    z = (x-1)/(x+1)
    assert F(0) <= z <= F(1,3)
    lo = 2*sum(z**(2*i+1)/(2*i+1) for i in range(20))
    return lo, lo + 2*z**41/(41*(1-z*z))

bit_lo,bit_hi = log_interval(F(2))
c_lo = 19*bit_lo + log_interval(F(1000003, 2**19))[0]
assert 4+F(1,2)+bit_hi/33 < F('4.53')
assert F(11,12)*c_lo - 1 - bit_hi/33 > F('11.64')
for x in ('4.53','11.64'):
    pos = F(15)+27*F(x)
    assert str(float(pos)) in body.split(r'\art{fig:proofmap}')[1].split(r'\stoppic')[0]

# The two words and the corresponding bijection of positions.
given = [(int(a),int(b),c) for a,b,c in
         (x.split('/') for x in foreach(r"\a/\b/\style").split(','))]
levels = (105,78,42,15)
left, right = (1,2,2,1),(2,1,1,2)
p = {levels.index(a):levels.index(b) for a,b,_ in given}
assert [p[i]+1 for i in range(4)] == [2,4,1,3]
for a,b,c in given:
    i,j = levels.index(a),levels.index(b)
    assert left[i] == right[j] == (1 if c=='kept' else 2)
    assert j//2 == ((i//2)+(left[i]-1))%2

# Count permutations by the cycle containing a distinguished letter.
# Either fix that letter or put it in an oriented 3-cycle.
def order(n):
    assert n > 0
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v

points = [tuple(map(int,q.split('/'))) for q in foreach(r"\n/\val").split(',')]
assert [i for i,_ in points] == list(range(37))
cycles = [1,1,1]
for i in range(3,37):
    cycles.append(cycles[i-1]+(i-1)*(i-2)*cycles[i-3])
assert cycles[9] == 5769
for n,y in points:
    assert y == order(cycles[n])
    assert y >= n//3 - n//9
    if n%9 == 0:
        assert 9*y == 2*n
assert [n for n in range(1,37) if n%3 == 0 and n%9] == [3,6,12,15,21,24,30,33]
assert (34+77-(77-3*25))%125 == 109
assert cycles[9]**2 == 33_281_361 and order(cycles[9]**2) == 4
assert order(cycles[10]) == 2 < F(20,9)
assert order(factorial(9)//factorial(3)) == (9-3)//(3-1) == 3
assert F(factorial(9),factorial(3)*factorial(6)) == comb(9,3)
print("Price bounds, four matched positions and 37 valuations checked.")

# Left-end weights and values at the primes in the sample cells for q=2.
for j,p,approx,exact in [(0,5,8,10),(1,11,16,22)]:
    a = 4 * 2**j
    assert [n for n in range(a+1,a*3//2+1)
            if all(n%d for d in range(2,isqrt(n)+1))] == [p]
    assert (2*a,2*p) == (approx,exact)
    assert f"{j}&({a},{a*3//2}]&{p}&1/{approx}&1/{exact}" in "".join(body.split())

# The two sections of the maximum of three affine functions in Section 7.2.
chart = body.split(r"\art{fig:affine-sections}")[1].split(r"\stoppic")[0]
def point(x, y):
    assert int(x) == x and int(y) == y
    return f"({int(x)},{int(y)})"
def plane(x, y):
    return point(24 + 72*x, 22 + 48*y)
x0, y0, xmax = F(4,3), F(3,2), F(7,3)
assert 3*x0-4 == 2*y0-3 == 0 and 3*xmax-4 == 2*3-3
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

# The two reductions need their own order of subtraction.
assert 18+9 == 11+16 == 27
X,Y = 25+18%5-11,16-9%5
assert (X,Y) == (digits["X"][1], digits["Y"][1])
assert (Y-X)%25 == 5*((18//5+9//5)%5) == 20
assert {a+b+c for a in range(5) for b in range(5) for c in range(5)
        if (59+25*(a+b+c)-109)%125==0} == {2,7,12}
assert 59+25*(4+3+0) == 234 and 234%125 == 109
assert r"59+25\cdot7=234\equiv109\pmod{125}" in body

def ratio(x):
    return max(0,2*x-1)

assert [ratio(x) for x in (F(1,20),F(1,2),F(3,4),1)] == [0,0,F(1,2),1]

# In the detail near s=3 the local plot coordinates are (s-3, value-2.5).
def envelope(s,loss):
    return max(0,min(max(s-1,2*s-3-loss),max(9-2*s,5-s)))

for s,old,new in [(F("3.05"),F("2.9"),F("2.7")), (F("3.1"),F("2.8"),F("2.8"))]:
    assert (envelope(s,0),envelope(s,F("0.4"))) == (old,new)
assert r"(.05,.4)--(.05,.2)" in body
assert all(envelope(3+F(k,100),0)>envelope(3+F(k,100),F(2,5)) for k in range(1,10))
print("Cell weights, remainders, support threshold and both scales of the facet diagram agree.")
