"""Read the assembled source and the actual PDF. Check interfaces in proof order."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from math import ceil, prod, lcm
from subprocess import check_output
import re
from pypdf import PdfReader
from paper_test import body, figures, labelled_pages, pdf, pieces

pages = labelled_pages()
declared = re.findall(r"\\label\{([^}]+)\}",body) + figures
# The two regular figure environments have ordinary labels as well.
assert set(declared) <= pages.keys(), set(declared) - pages.keys()
refs = lambda t: set(re.findall(r"\\(?!href)[A-Za-z]*ref\{([^}]+)\}",t)) - {"#1"}
assert refs(body) <= pages.keys(), refs(body) - pages.keys()
assert body.count(r"\appendix") == 1
assert body.index(r"\label{end:proof}") < body.index(r"\appendix") < body.index(r"\label{sec:scope}")

def ordered(keys):
    entries = keys.split()
    keys_in_sect = re.findall(r"\\sect\{[^}]+\}\{([^}]+)\}",body)
    def locate(key):
        if key.startswith("fig:"):
            return body.index(r"\art{"+key+"}")
        if key in keys_in_sect:
            return re.search(r"\\sect\{[^}]+\}\{"+re.escape(key)+r"\}",body).start()
        return body.index(r"\label{"+key+"}")
    positions = [locate(key) for key in entries]
    assert positions == sorted(positions), entries
    folios = [pages[key] for key in entries]
    assert folios == sorted(folios), list(zip(entries,folios))

ordered("""sec:series-start th:rh sec:opening eq:prime-minimum eq:integer th:moving
cor:prime-bins eq:explicit-power eq:block-check sub:guide sec:collisions eq:v-power
eq:v-valuation sec:before-reduction ex:odd eq:v-diagonal eq:w-read
sec:local sec:more-sites sec:cost-plan sec:comparisons lem:finite-lift lem:replacement
sec:rows sec:cross lem:motion eq:joint sec:four-certificate eq:two-chords th:side-obstruction
eq:pair-margin sec:three-rays eq:four-site sec:flat sec:wire-sums lem:weighted-count eq:wire-list
eq:wire-shift lem:wire-sums eq:priced-sums sec:quadratic-form
sec:grid sec:motion lem:regular sec:height eq:target-product th:rough prop:matrix-price
th:prefix cor:prefix sec:price-computation sec:permute prop:read eq:baseline
sec:rows-reflection prop:vertical sec:sectors
sec:k8-digit eq:aux-sites eq:budget eq:actual-bit th:digit eq:vertical-length eq:balance eq:retain eq:pin eq:aux-integer eq:initial-bands eq:row-table eq:row-translations eq:row-weight
eq:pair-difference eq:digit-error ex:two-rows fig:digit-grid eq:good eq:boost eq:four-sums eq:initial eq:copylower eq:sec1 eq:gainread sec:assembly eq:digitwidth eq:assembled
sec:projection eq:projection lem:projection eq:valuation eq:local-totals ex:projection fig:projection sec:finite-tags th:finite-tag sec:k9-input th:digit-tag eq:k9-seeds eq:k9-test cor:finite-digits
sec:finite-activation th:finite-activation sec:sensors eq:excess eq:aux-tent eq:gap-width eq:tent eq:seed-length eq:phasechoice
eq:integercheck eq:pntband eq:bothsets eq:raw-both eq:interval-gap eq:aux-cost eq:k9-endpoint
sec:extraction eq:directdigit eq:binarytranslation lem:digittranslate eq:aux-bits eq:output-bits
eq:pressureupper eq:sectorlift eq:complete-bit eq:recover eq:recoveredpressure
sec:finite-test sec:four-proof sec:patch sec:diagonal sec:height-proof
lem:grid-prices sec:depth sec:retained-comparison sec:mixture
eq:exception-u th:weighted eq:window eq:prime-part sec:moments eq:prime-average
cor:translated sec:poles eq:prime-generator eq:radius-series eq:wave lem:phase
th:radius end:proof sec:scope sec:certificate sec:price-enumeration sec:certificate-scale
sec:certificate-search sec:copy-criterion sec:copy-hulls th:free-copy
sec:copy-cuts th:copy-cuts eq:copy-counts sec:copy-queries cor:copy-queries
sec:recovery sec:squares prop:four-coefficients sec:verification""")
for key, required in [
    ("opening", "th:moving sec:finite-test sec:k8-digit eq:start-binary eq:integer"),
    ("coefficients", "eq:block-check lem:projection eq:valuation eq:projection sec:projection eq:local-totals"),
    ("correction", "th:digit eq:row-translations"),
    ("pair-examples", "eq:allocation eq:correction eq:flat-bit ex:two-rows eq:pair-difference sec:k8-digit"),
    ("k8assembly", "th:digit eq:budget eq:balance eq:actual-bit eq:vertical-length"),
    ("digit-proof", "th:digit eq:row-translations th:digit-tag eq:k9-seeds eq:k9-test lem:qualify"),
    ("guide", "eq:integer eq:block-check eq:binarytranslation sec:matrix-price"),
    ("local", "eq:v-diagonal eq:w-read eq:prime-minimum th:rough prop:vertical sec:finite-test th:finite-activation"),
    ("matrix-price", "eq:v-diagonal lem:weighted-count"),
    ("residues", "eq:target-product"),
    ("height-proof", "th:rough lem:grid-prices"),
    ("gap-patch", "th:side-obstruction sec:four-certificate"),
    ("mirror", "prop:read eq:vertical-list eq:vertical-row"),
    ("k8increment", "th:digit eq:aux-integer eq:vertical-cutoffs lem:fan lem:split prop:vertical eq:actual-bit eq:good eq:probe eq:bose lem:sector eq:complete eq:sec1 eq:copylower eq:balance"),
    ("k8sensors", "eq:integer eq:initial-bands eq:aux-sites eq:seed-length eq:block-check eq:excess eq:budget eq:bothsets eq:pntband "
                  "lem:qualify th:finite-activation eq:k9-increment eq:raw-both eq:hingevalue lem:radial lem:sector"),
    ("k8extraction", "eq:excess eq:phasechoice eq:bose eq:hinge eq:aux-integer eq:aux-cost ex:sector-matrix "
                     "lem:taps eq:sectorlift eq:directdigit eq:read-sum eq:binarytranslation eq:k8-digitresult eq:k9-endpoint lem:sector"),
    ("prefix", "cor:prefix lem:fees sec:certificate"),
    ("search", "cor:prefix eq:pressureupper eq:aux-bits eq:output-bits sec:certificate "
               "eq:sectorlift eq:recover eq:recoveredpressure eq:excess th:moving eq:block-check eq:integercheck eq:vertical-length eq:start-binary"),
    ("certificate", "eq:start-binary eq:vertical-length sec:assembly eq:integercheck sec:extraction "
                    "eq:binarytranslation eq:pressure eq:initial-bands eq:aux-bits eq:output-bits eq:aux-cost "
                    "sec:price-computation sec:price-enumeration eq:list-margin eq:recover th:digit cor:prefix th:prefix"),
    ("scope", "cor:prime-bins eq:integer sec:price-computation sec:certificate"),
    ("verification", "th:moving eq:list-margin sec:certificate sec:copy-criterion sec:recovery"),
    ("copy-criterion", "prop:partition sec:reads eq:finlabels prop:vertical eq:fincopy-price"),
    ("mirror", "sec:copy-cuts"),
    ("k8layout", "th:free-copy sec:copy-criterion"),
    ("mixture", "th:moving eq:exception-u eq:window"),
    ("moments", "th:weighted eq:exception-u eq:window eq:prime-average"),
    ("radius", "th:weighted eq:exception-u cor:translated eq:wave lem:phase th:rh eq:radius-series eq:radius-distance")]:
    lacking = set(required.split()) - refs(pieces[key])
    assert not lacking, (key, lacking)
# Only the two short reading directions point to Appendix C.
appendix_c = set(re.findall(r"\\label\{([^}]+)\}",pieces["copy-criterion"])) | {"fig:copy-region"}
main = body.split(r"\appendix",1)[0]
assert refs(main) & appendix_c == {"sec:copy-cuts","th:free-copy","sec:copy-criterion"}
for proof in re.findall(r"\\begin\{proof\}(.*?)\\end\{proof\}", main, re.S):
    assert not refs(proof) & appendix_c
# No use of the digit inequality in the two postponed arguments.
deferred=body.split(r"\label{sec:four-proof}",1)[1].split(r"\division{zeros}",1)[0]
assert not refs(deferred).intersection({"th:moving","th:digit","th:digit-tag","th:finite-activation","th:rh","th:radius"})
# The digit theorem proves exactly three claims before the tag rules.
digit = body.split(r"\label{th:digit}",1)[1].split(r"\end{theorem}",1)[0]
assert digit.count(r"\item") == 3 and r"eq:k9-seeds" not in digit
assert r"tag \(m\)" not in digit and r"eq:balance" in digit
tag = body.split(r"\label{th:digit-tag}",1)[1].split(r"\end{theorem}",1)[0]
for s in (r"p\geX/b^5",r"x_i",r"th:digit",r"eq:k9-seeds",r"\xi_j\les\le\xi'_j",
          r"tag\(m\)",r"|s-1|\le\tau",r"\tau=1/(16m^{1200})"):
    assert s in "".join(tag.split()), s
# The numerical illustration can cite RH. It must not provide a lemma to the proof.
later = set(re.findall(r"\\label\{([^}]+)\}",pieces["recovery"]))
proof_end = r"\begin{proof}[Proof of Theorem~\ref{th:rh}]"
assert body.count(proof_end) == 1
assert body.index(r"\label{th:radius}") < body.index(proof_end) < body.index(r"\appendix")
assert not refs(body.split(r"\appendix",1)[0]) & later
assert "th:rh" in refs(pieces["recovery"])
for proof in re.findall(r"\\begin\{proof\}(.*?)\\end\{proof\}", body.split(proof_end)[0], re.S):
    assert not refs(proof) & later

# The auxiliary prime table is chosen independently of every shift.
# A shift vector with no failed intervals gives an empty product, equal to 1.
def compact(name):
    return "".join(pieces[name].split())

for key, fragments in {
    "opening": (r"U_P^m\le(q^mm^{32})^{D_P}", r"\alpha\lel<d\le\delta", r"12/11",
                r"2t<C_0",r"F_e<2^{C_0}",r"|\mathcalE_e|_{\log}=\logF_e",
                r"C_0=2^{14}a=2^{152}",r"J\le2^{\floor{t/16}}",r"a=2^{138}",
                r"t=\max\{N,1+\ceil{C_0/\epsilon}\}",r"X=2^{(2J+100)t}",r"\epsilonL_b\log\tau>"),
    "search": (r"F_e\leb^2<2^{C_0}",r"t>a"),
    "k8layout": (r"|L|_{\log}=c",),
    'k8sensors': (r'\logF_e\geC_0c', r'M=32CU_*',
                  r'\sigma=2^{-H}', r'\omega=\sigma\,2^{-w-6}',
                  r'V_{\rmorig}\preceq\HH(T)+\BB+C_{\rmaux}+D_{\rmout}+n+1/4'),
    'walk': (r'R(0)\preceqR(\Delta)+\epsilon',
             r'|z^{(j)}|\exp(-\Gamma_j-c_j)+\exp(-\rho_j)<1'),
    'k8extraction': (r'Y_*=\HH(T)+\BB+C_{\rmaux}+C_{\rmadd}',
                     r'C_q=nw+\sum_ir_i(\#\mathcalI_i+1)(1+V_*\maxS_i)'),

    "mixture": (r"rC_0\log2",r"2rCU_*+2",r"B=c+32(\logm)/m",r"<C_0\log2",r"B+1/m",r"2C_0r\let",r"2^{C_0r},2^{2C_0r}"),
    "radius": (r"2^{C_0r}\les\le2^{2C_0r}",r"(\sqrtT-2\pi/|\gamma|)/4",r"(|I|-3h)/4",r"<C_0\log2",r"\frac{32\logm+3}{m}"),
}.items():
    for fragment in fragments:
        assert fragment in compact(key), (key,fragment)

assert compact("k8sensors").count("M=32CU_*")==1 and "M=32CU_*" not in compact("opening")
assert r"checkShift\_iff" in pieces["verification"] and r"checkScale\_iff" in pieces["verification"]
assert r"\(k/b\)" not in pieces["verification"]
# Each full failed interval contributes a 1/128 fraction. The lower
# bound on the mass retains at least half; the errors cost at most 4.
assert F(1,256)*2**14==64 and (64-1)*2-4>32
assert 4*F(5,32)<1 and 6*F(1,32)<1
# Extract the two output sites and the two cases for the read at the output from the text.
extraction = compact('k8extraction')
def exactly_one(pattern):
    found = re.findall(pattern, extraction)
    assert len(found)==1, (pattern, found)
    return found[0]
x = int(exactly_one(r'powerat\}\(D/(\d+),-b_0\)'))
y = int(exactly_one(r'weneeditat\\\(D/(\d+)\\\),aquarter'))
ratio = int(exactly_one(r'b_0=2\^w\\omega=\\sigma/(\d+)'))
assert r'4r-2b_0\ger' in extraction and r'C=b_0' in extraction
assert r'2b_0/\kappa<1/\kappa' in extraction
copies,hinge = map(int, exactly_one(r'\\frac\{nw\}(\d+)b_\\kappa\(\\sigma/(\d+)\)'))
assert r'k=2^j,0\lej<w' in ''.join(re.sub(r'\\(?:quad|[, ])', '', pieces["k8extraction"]).split())
assert hinge*2*x == ratio and copies == x
assert (x,y) == (4,16)
for w,scale in ((1,0),(4,16),(17,1027),(1024,255)):
    sigma=F(1,2**scale)
    b=sigma/ratio
    omega=sigma/2**(w+6)
    assert b==2**w*omega<sigma/4-omega
    assert all(2**j*omega<=b for j in range(w))
    assert y == 4*x
    for m in range(-18,21):
        r=m*b/6
        assert (4*r-2*b>=r if r>=b else b>=r)
    assert 0<2*b<1
    for s in (sigma/hinge,sigma/4):
        assert s/x-2*b==(s-sigma/hinge)/copies
    assert b/sigma==F(1,64)

# Section 7.3.4 decides the relaxed inequalities without evaluating
# a logarithm. Appendix B.1 must supply the required enclosure.
for fragment in (r"k\le2^L",r"\delta/L",r"\delta\log2",r"r^k\les^h"):
    assert fragment in compact("prefix"), fragment
for fragment in (r"a/(j+1)",r"(a+1)/(j+1)",r"a=\floor{(j+1)x}"):
    assert fragment in compact("certificate"), fragment
from math import isqrt
for x2 in (F(0),F(4,9),F(2),F(101,13)):
    for k in (2,3,4,17,128):
        L=(k-1).bit_length()
        assert 2**(L-1)<k<=2**L
        for delta in (F(1,3),F(4),F(13,17)):
            d=ceil(L/delta)
            a=isqrt(int(x2*d*d))
            assert F(a,d)**2<=x2<F(a+1,d)**2 and F(L,d)<=delta
# The sign of (log r)/h - (log s)/k is unchanged when both
# denominators are cleared using their lcm rather than their product.
for r in (F(1,3),F(1),F(4)):
    for s in (F(1,4),F(1),F(8)):
        for h,k in ((2,3),(4,6),(3,3)):
            d=lcm(h,k)
            assert (r**k<=s**h)==(r**(d//h)<=s**(d//k))

# Small rational test of the list used BEFORE the sector search. Two
# lanes, one two-component early signal, one two-bit late signal, and
# a three-bit output on each lane. This tests the schedule, not the
# growth assumptions on the actual prime grid.
def rational_schedule():
    n,w,sigma,h,v = 2,3,F(1,2),4,5
    early=[(F(1),F(3,2)), (F(3,4),F(1))]
    late=[(F(1),F(4))]
    fee=re.findall(r'\\sigma/(\d+)=8/d', compact('certificate'))
    assert fee==[str(hinge)]
    rows=[]
    cap=1+n*w
    charge=F(0)
    for intervals,depth in [(early,1),(late,2)]:
        assert prod(R/l for l,R in intervals)==2**depth
        for lane in range(n):
            charge+=depth*(1+v*max(R for l,R in intervals))
            cap+=depth*(1+v*ceil(max(R for l,R in intervals)))
            for l,R in intervals:
                for j in range(depth):
                    a=l*2**j
                    rows.append(((R+a)/2,h*a,h*R,v,v-2*h))
    assert len(rows)==8 and charge==101
    for lane in range(n):
        for j in range(w):
            rows.append((sigma/int(fee[0]),sigma/ratio,sigma/ratio,F(1,4),0))
            charge+=1
    assert len(rows)==14 and charge==107
    d=2**(1+6)  # the small test takes sigma=1/2
    assert d==lcm(*(x.denominator for row in rows for x in row))
    assert all((R*d).denominator==1 for l,R in early+late)
    assert d==128 and cap==113 and charge<=cap
    assert all((d*x).denominator==1 for row in rows for x in row)
    minimum=d*cap
    for request in (0,1,minimum-1,minimum,minimum+1,10**6):
        A=max(minimum,request)
        assert F(A,d)>=charge and A>=request and 1+F(1,A)>1
        for j,(xi,left_fee,right_fee,left_site,right_site) in enumerate(rows):
            assert xi>0 and xi*(left_site-right_site)==left_fee+right_fee
            # Choose a nonconstant vector of both degrees.
            z=-left_fee*(j+2)-right_fee*j
            assert (d*z).denominator==1 and z<0
    # A small logarithm example only. Exponentiating at the schedule
    # above would needlessly expand a number of size exponential in d.
    assert 1/(1-F(3,2)**(-4*F(3,4)))==F(27,19)
rational_schedule()

# Verify denominators as integers. Do not materialize the huge tables.
for key in (r'd=2^{H+6}',r'2mbC=2^{1+(3J+105)t}',r'b_0=1/d',r'32mb^3'):
    assert key in compact("certificate")
for J,t in ((10,1),(13,2),(40,3),(100000,200)):
    assert 1+(3*J+105)*t<=20*J*t
    assert 5+(J+3)*t<=20*J*t
    if J>40: continue
    b=2**t; m=b**J; C=m**2*b**104; H=20*J*t; d=2**(H+6)
    denoms=[F(1,d).denominator,F(1,4).denominator]
    for sh in range(-t,t):
        for j in (0,1,C//2,C-1):
            l,R=(F(2)**sh*F(C+j+s,2*m*C) for s in (0,1))
            for x in (l,R,m**10*l,m**10*R,(l+R)/2):
                denoms.append(x.denominator)
                assert d%x.denominator==0
    l=F(1,32*m*b**3);R=m*m*l
    for j in range(2*J*t):
        for x in (R,(R+2**j*l)/2,m**10*2**j*l,m**10*R):
            denoms.append(x.denominator)
    assert lcm(*denoms)==d

# All choices of the number of outputs have the same strict separation.
for n in (1,2,3,5,100):
    assert 16*n-1-F(3*n,4) > 13*n > 10*n > 4*n > 3*n+F(1,4)+F(n,4)
for fragment in (r"Y_U\geY_*+16n-1-3n/4>Y_*+13n",
                 r"Y_U\leY_*+3n+1/4+n/4<Y_*+4n"):
    assert fragment in compact("search"),fragment
for fragment in (r"Y_U\leY_*+16n\log2", r"Y_U>Y_*+10n",r"16\log2<12",r"A\gedC_q"):
    assert fragment in compact("certificate") and fragment not in compact("search"),fragment
# The output references cancel once. The same two auxiliary and new
# wire totals occur on both sides, without a separate charge for k=1.
for n in (1,2,15):
    for aux,out,add,raw,budget in [(0,1,2,0,3),(2,3,5,7,11)]:
        vaux=raw+budget+aux+F(n,2)
        vorig=vaux+out+F(n,2)+F(1,4)
        upper=vorig+add+F(n,64)-out
        target=raw+budget+aux+add
        assert upper==target+n+F(n,64)+F(1,4)
        assert upper<=target+3*n+F(1,4)
        assert raw+budget+16*n+aux+add-1==target+16*n-1
for item in (r'P_\kappa+D_{\rmout}\preceqV_{\rmorig}+C_{\rmadd}+n/64',
             r'Y_*+16n\preceq\JJ(T^+)+C_{\rmaux}+C_{\rmadd}',r'\barP_\kappa+C_q/\kappa',
             r'Y_*+16n-1\preceqP_\kappa',r'\barP_\kappa\preceqP_\kappa'):
    assert item in extraction,item

lower,part=compact("search").split(r"\begin{proof}",1)
phase,tail=part.split(r"\end{proof}",1)
assert not tail
assert r"Y_U>Y_*+10n" not in compact("search")
assert "sec:price-enumeration" not in lower and "sec:certificate-search" not in phase
certificate=compact("certificate")
# The proof of the exceptional-set bound and every other proof in the
# main text must stand independently of the separate certificate search.
aux = set(re.findall(r"\\label\{([^}]+)\}", pieces["certificate"]))
for proof in re.findall(r"\\begin\{proof\}(.*?)\\end\{proof\}", body.split(r"\appendix",1)[0], re.S):
    assert not refs(proof) & aux
assert "sec:certificate" in refs(pieces["prefix"]) and "sec:certificate" in refs(pieces["search"])
assert "sec:certificate" not in refs(pieces["opening"])
def sequence(text, keys):
    positions = [text.index(k) for k in keys]
    assert positions == sorted(positions), (positions,keys)
sequence(lower,["eq:vertical-length","eq:k8-digitresult","eq:integercheck","sec:extraction",
    "eq:recoveredpressure","eq:recover}","eq:sectorlift","eq:list-margin",r"Y_U\geY_*+16n-1-3n/4>Y_*+13n"])
sequence(phase,["eq:excess","eq:aux-tent","lem:qualify","eq:tent","eq:bothsets",
    r"\(\kappa\geC_q\)","eq:pressureupper","cor:prefix",r"Y_U\leY_*+3n+1/4+n/4<Y_*+4n","eq:list-margin"])
sequence(certificate,["eq:vertical-length","eq:integercheck",r"Y_U>Y_*+10n",
    "sec:price-computation",r"0,\ldots,M'-1","sec:certificate-scale",
    "sec:certificate-search",r"\ref{sec:price-enumeration}",r"Y_U\leY_*+16n\log2",
    "eq:list-margin","cor:prefix","th:prefix"])
assert phase.count("eq:pressureupper")==2
assert not any('eq:pressureupper' in a or 'eq:excess' in a for a in (lower,certificate))
assert r'16n\log2' not in phase and 'eq:recoveredpressure' not in phase
assert r'A_0=d\left(1+nw+\sum_ir_i(\#\mathcalI_i+1)(1+V_*R_i)\right)' in certificate
assert r"A=\max(A_0,A')" in certificate
for n in [1,2,10**6]:
    assert 16*n-1-F(3*n,4)>13*n>16*n*F(3,4)>16*n*F(2,3)>10*n>3*n+F(1,4)+F(n,4)
# The depth increases only after fixing both the prime grid and the scale.
sequence(certificate,[r'A\gedC_q',r"M'=1,2,\ldots",r"N_c=1,\ldots,M'",
                      'eq:binarytranslation',r'\HH(T)+\BB+C_{\rmaux}+C_{\rmadd}+16n\log2'])

printed = check_output(["pdftotext","-layout",str(pdf),"-"], text=True).strip().split(chr(12))
assert len(printed) == len(PdfReader(pdf).pages)
assert all(1 <= p <= len(printed) for p in pages.values())
assert all(p.strip() and "??" not in p for p in printed)
for i,p in enumerate(printed,1):
    if len(p.strip()) <= 320:
        # A lone bibliography entry may occupy the last page.
        assert i == len(printed) and "References" in p and re.search(r"\[\d+\]",p), i
assert "Proof of Theorem" in " ".join(printed[pages["th:radius"]-1:pages["end:proof"]])
print(f"Proof order, pressure margins, {len(pages)} labels and {len(printed)} pages checked.")
