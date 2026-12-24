"""Finite calculations for the vertical permutation and its digit estimate.

Place beside mirror.tex or set PAPER_SOURCE to the manuscript source directory.
No PDF, external packages or generated files are needed. Indices are zero-based
except for the four positions printed in the figure. The numerical checks below
use small examples of the construction. They do not prove the price bounds.
"""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial, log, prod
import os
from pathlib import Path
import re


def manuscript():
    here = Path(__file__).resolve().parent
    roots = [Path(os.environ["PAPER_SOURCE"])] if "PAPER_SOURCE" in os.environ else [
        here, Path.cwd(), Path.cwd() / "paper" / "source"]
    source = next((p for p in roots if (p / "mirror.tex").is_file()), None)
    if source is None:
        raise SystemExit("Set PAPER_SOURCE to the directory containing mirror.tex.")

    def read(name):
        return re.sub(r"(?<!\\)%[^\n]*", "", (source / (name + ".tex")).read_text(encoding="utf8"))

    files = ("paper", "local", "permutations", "mirror", "k8layout", "k8filter", "k8increment",
             "correction", "k8assembly", "search", "dependencies", "navigation",
             "quadratic", "wiresums", "k8sectors", "profiles", "scaling", "flat", "four-gap", "square-test", "scope", "verification",
             "triangle-block", "addition", "labels", "unique", "rows", "calibrate", "k8sharing", "factors", "k8angles")
    tex = {key: read(key) for key in files}
    labels = {
        "lem:wire-sums": ("wiresums", "quadratic", "profiles", "dependencies"),
        "eq:priced-sums": ("wiresums", "profiles"),
        "eq:table-parallelogram": ("quadratic", "quadratic"),
        "lem:weighted-count": ("wiresums", "wiresums", "k8sectors"),
        "eq:wire-list": ("wiresums", "wiresums", "k8sectors"),
        "eq:wire-shift": ("wiresums", "quadratic", "k8sectors"),
        "sec:rows-reflection": ("mirror", "permutations", "scope"),
        "sec:vertical-site": ("mirror", "verification"),
        "sec:wires": ("calibrate", "mirror"),
        "sec:rows": ("rows", "mirror"),
        "eq:finlabels": ("labels", "mirror", "dependencies"),
        "eq:binsum": ("addition", "mirror"),
        "lem:motion": ("unique", "dependencies"),
        "eq:digit-commutator": ("mirror", "mirror"),
        "eq:vertical-list": ("mirror", "mirror"),
        "eq:vertical-row": ("mirror", "mirror"),
        "prop:read": ("factors", "mirror", "k8sharing"),
        "eq:baseline": ("factors", "k8angles"),
        "lem:split": ("k8angles", "k8increment"),
        "eq:actual-bit": ("k8layout", "k8increment", "k8assembly"),
        "sec:quadratic-form": ("quadratic", "scaling", "dependencies"),
        "sec:grid": ("scaling", "dependencies"),
        "eq:two-chords": ("four-gap", "flat", "square-test", "wiresums"),
        "prop:vertical": ("mirror", "local", "permutations", "k8layout", "k8filter", "k8increment", "dependencies"),
        "eq:vertical-length": ("k8layout", "k8filter", "correction", "k8assembly",
                               "scope", "verification", "search", "dependencies"),
        "eq:vertical-support": ("k8filter", "k8increment"),
        "eq:vertical-bins": ("k8filter", "k8increment"),
        "eq:vertical-cutoffs": ("k8filter", "k8increment"),
        "eq:initial": ("k8increment", "verification"),
        "eq:copylower": ("k8increment", "k8increment", "verification"),
    }
    for key, (owner, *uses) in labels.items():
        assert tex[owner].count(r"\label{" + key + "}") == 1, key
        for part in uses:
            assert "ref{" + key + "}" in tex[part], (part, key)
    # The signed grid calculation is in the squared-distance test. Both
    # permutation figures are in the later section on word prices.
    problem = "".join(tex["permutations"].split())
    assert "Forafixedword\\(y\\)" in problem and "everypair\\((Y,\\pi)\\)" in problem
    assert r"A=(-300,0)" in problem and r"B=(300,0)" in problem and "distanceof99" in problem
    assert r"\log(n!)/600" in problem and r"n!\len^n" in problem
    assert r"\log_2n>600\cdot0.85=510" in problem
    for owner, fig in (("quadratic","power-grids"), ("quadratic","power-widths"),
                       ("mirror","vertical-words"), ("mirror","wiretie")):
        key = "fig:" + fig
        assert tex[owner].count(r"\art{" + key + "}") == 1, key
        assert sum(part.count(r"\art{" + key + "}") for part in tex.values()) == 1, key
        assert r"\getrefnumber{" + key + "}" in tex["navigation"], key
    assert r"\ref{fig:power-grids}" in tex["quadratic"]
    assert r"\ref{fig:power-widths}" in tex["quadratic"]
    inputs = re.findall(r"\\input\{([^}]+)\}", tex["paper"])
    order = ("unique", "four-gap", "square-test", "flat", "wiresums", "quadratic", "triangle-block", "motion", "copy", "labels", "regular",
             "grid", "matrix-price", "calibrate", "residues", "permutations", "factors", "mirror", "k8sectors", "profiles", "k8masks", "k8layout", "k8angles",
             "k8filter", "ordered", "correction", "pair-examples", "k8increment", "k8assembly")
    assert all(inputs.count(name) == 1 for name in order)
    assert [name for name in inputs if name in order] == list(order)
    for old in ("lem:rows-prefix", "th:rows-reflection", "eq:rows-finite",
                "eq:vertical-certificate", "eq:vertical-cheap"):
        assert not any(old in t for t in tex.values()), old
    # Verify the formulae under test, ignoring line wrapping and TeX spacing.
    def compact(s):
        return "".join(s.replace(r"\,", "").replace("\\ ", "").split())
    for part, fragments in {
        "mirror": [r"\log=\log_2", r"H=T^2", r"V=(0,1)", r"Q=(0,H)",
                   r"A=(-3H,0)", r"B=(3H,0)", r"I=\{A,O,B\}", r"S=I\cup\{(0,-4H)\}",
                   r"K=\{O,Q\}", r"W=W(S)=8H", r"\lambda=W(I)=6H",
                   r"(\pi Y)_{\pi(i)}=Y_i", r"e_\pi^S\otimes e_Y^K\otimes e_{\pi Y}^V",
                   r"e_\pi^S\otimes(e_Y\otimes e_{\pi Y})^Q", r"t_n&=J(Z_n)-W\log(n!)",
                   r"J(A_n^+)+n(H-1)\log q\ge J(Z_n)", r"J(A_n)=W\log(n!)+nH\log q",
                   r"k\ge(2T)^6",r"Y_0=9T^5",r"d=q^k",r"n=q^{d(d+1)/2+d}",
                   r"t_n>\left(2H-\frac3{2T}\right)n\log q",
                   r"J(A_n^+)-J(A_n)>\left(1-\frac3{2T}\right)n\log q",
                   r"X=\sum_{x\in\F_q^d}e_x^I\otimes x^Q", r"(\tau_jf)(x)=f(x+u_j)",
                   r"\tau_jN_i-N_i\tau_j=\mathbf1_{i=j}\tau_j",r"F\tau_jE=I_r",
                   r"2r-h=(\sum_{s=0}^{q-1}(-1)^s)^d\ge0",
                   r"e_j^A\otimes e_*^B-e_*^A\otimes e_j^B",r"P=(0,-Y_0)",
                   r"|PA|=|PB|=\sqrt{Y_0^2+\lambda^2/4}\le Y_0+\lambda^2/(8Y_0)=Y_0+1/(2T)",
                   r"(\tau_j E)^{\mathsf t}", r"D_{\{A,B\}}(r)D_{\{P,Q\}}(d)",
                   r"\lambda\log r+(Y_0+H)\log d\le J(X)+J(K_*)\le J(X)+w\log d+Y_0+\lambda",
                   r"J(X)-\lambda\log h\ge (H-1/(2T))\log d-2\lambda-Y_0",
                   r"\theta=(\pi_y,\ldots,\pi_y)\rho^{-1}",r"b=(n!)^a",
                   r"\rho=\theta^{-1}(\pi_y,\ldots,\pi_y)",
                   r"W'=W(S\cup\{Q\})",r"(W'-W)\log b",
                   r"J\left(\sum_y e_y^S\otimes\bigotimes_{j=1}^{2n} y_j^Q\right)\le a t_n+W\log m",
                   r"e_y^S\otimes e_{x-y}^{I\cup\{Q\}}",r"W'-W=\lambda'-\lambda",
                   r"h=q^d", r"a=k+1", r"q^a\ge2d",
                   r"u=q^{d(d+1)/2}", r"Q_i=v_iv_i^{\mathsf t}", r"2,4,1,3",
                   r"\ell(v)=\sum_j v_j=1",r"s=q^{d-1}=h/q",r"v\mapsto v+\ell(v)g",
                   r"qus=n",r"m=(s!)^{2qu}",r"g=x-y",r"x_j=y_j+g_j",
                   r"2nJ(X)+W'\log m\le a t_n+W\log m+2n\lambda'\log h",
                   r"\frac{a}{2n}t_n+(\lambda'-\lambda)\frac1s\log\frac{h^s}{s!}",
                   r"\frac{k+1}{2n}t_n\ge \big((H-1/(2T))k-3H\big)\log q-2\lambda-Y_0"
                   r"> (k+1)(H-2/(3T))\log q",r"16T^2+9T^5<10T^5< k/(6T)"],
        "factors": [r"determine an injection",r"\sum_u e_u^{K_1}\otimes e_{f_i(u)}^{K_2}",r"B=W(K_1\cup K_2)\log b",
                    r"p_a=p(T')+aB", r"p_1\le p(Y)+aW(K_2)\log r",r"p_a\le (1-a)p_0+ap_1"],
        "k8sharing": [r"u\mapsto f-u",r"W(K_1\vee K_2)\log|G|"],
        "k8layout": [r"u_j=N-j+P_0+1", r"R_j=u_j^{40}",
                     r"T_*=R_m^{3000}",r"H_*=T_*^2=R_m^{6000}",r"k_*=(2T_*)^6",
                     r"first position \(j=m\)", r"d_*=2^{k_*}", r"n=2^{d_*(d_*+1)/2+d_*}"],
        "k8filter": [r"T_0=B^{120}", r"H_0=B^{5000}", r"H_0\le B^{6000}\le H_*",
                     r"D_0=2n_\circ+1", r"n_\circ=B^{371}", r"W_*=n_\circ w_0=B^{121}",
                     r"[-W_*-g,-g]",r"[g,W_*+g]",r"v=\pi^{-1}u",
                     r"nc(g+W_*^{-2})",r"mH_0\le Z=m^{60}B^{12600}",
                     r"u^2=\pi(Yv)-a'u", r"2^n n!\cdot 2^{2n(D_0+1)}\cdot Q^{n(D_0+2)}",
                     r"h_{K_1}(s,r)=H_*r_+"],
        "k8increment": [r"H_*\max(3|s", r"\ind_{\mathcal B}(P)\min(r_+,g_\pi(P))", r"2\gamma s\le r\le T_0s",
                        r"E/n&=\frac{(2+r_i)c}{Q_{\rm row}}+2c(g+W_*^{-2})",
                        r"2B^{742}\left(\frac{r+1}{2Q_{\rm row}}+\frac1{H_0}\right)",
                        r"8B^{742}/H_0+4B^{-200}\le5B^{-200}<c/T_0",
                        r"\JJ(T_{j*})\preceq\Pi_j=\HH(T_j)+\BB_j",r"G_V=\JJ(A_n^+)-\JJ(A_n)",
                        r"\JJ(T_{j*}^V)-\Pi_j\succeq G_V-E\ge n(c-3c/T_0)",
                        r"\frac{\Delta_j}{n}\succeq(1-\gamma)(c/2-6\eta-8\gamma/\sigma)-cv_\star",
                        r"\lambda=\gamma\sigma/(1-\gamma)\in(0,1)",r"\int(S-I)\dd\Lambda\preceq\lambda(\Delta_j/n+cv_\star)+3c/T_0",
                        r"c-\frac{3c}{T_0}\preceq\frac{\JJ(T_{j*}^V)-\Pi_j}{n}\preceq c+\lambda(\Delta_j/n+cv_\star)-\int(S-I)\dd\Lambda",
                        r"\rho_j=f+\omega_j-d_j", r"nNc/(2H_*)"],
    }.items():
        for fragment in fragments:
            assert compact(fragment) in compact(tex[part]), (part, fragment)
    assert "n!" in tex["mirror"] and "n!" in tex["k8filter"]
    assert r"\max(n-1,\nu)" not in compact(tex["mirror"])
    assert "allpositionspassatthispair" not in compact(tex["scope"])
    assert r"searchforthefirstboundinProposition~\ref{prop:vertical}" not in compact(tex["k8layout"])
    for part, fragments in {
        "unique": [r"D_jL_i+L_iD_j=\mathbf1_{i=j}I",
                   r"c=\tfrac12(P_{00}-P_{10}+P_{01}-P_{11})",
                   r"m(h+1)C/n+2^{-h-1}M\sum_{i=1}^m\lgz r_i"],
        "square-test": [r"c_j=2^j X_jZ_j", r"c_j-c_{j+1}\le1/m", r"a+v\le c_j+e_j",r"v(a+c_j-b)\ge a(v+b-e_j)\ge ag\ge vg",r"1/(4D_0)"],
        "four-gap": [r"2X'Z'=XZ"],
        "flat": [r"\eqref{eq:two-chords}", r"[p,q]_t=[u,l]_t", r"tD(p,q)=D([u,r]_t,[u,l]_t)\le tD(r,l)"],
        "quadratic": [r"\ref{fig:power-grids}",r"\ref{fig:power-widths}",
                      r'G_{d,n}(u)=\max_{\substack{j\in\Z\\|j|\le n}}\{jd\,u-(jd)^2/2\}',
                      r'G(g\cdot P)+pq\,G(h\cdot P)',r'G_{\delta/m,mN}',
                      r"4(f(1)+f(3))\le 2(f(1)+f(3)+f(5)+f(7))+\epsilon",
                      r"k\ge16",r"\delta=k^{-2}, N=k^3",r"|J(v,d,n)-\ell^2 C|\le1/k",r"e^{-x_i}+e^{-y_j}\ge1",
                      r"w\floor{t/w+1/2}",r"\ell d\delta(n+N)/2\le1/k",
                      r"k\ge\max(16,m)",r"4(2+pq+m^2)B^2/k\le\epsilon",r"\le\epsilon/d_0^2"],
        "scaling": [r"N=\floor{16B/g}+1",r"k=\floor{4N/\varepsilon}+1",r"\xi=(\varepsilon/(2N))^2",
                    r"(2k)^{-1}\Z",r"every map from \(I\) to these marks",r"(1/4,1/4)+A^{-1}u_i/N",r"N\sqrt{\xi}+2N/k\le\varepsilon"]
    }.items():
        for piece in fragments:
            assert compact(piece) in compact(tex[part]),(part,piece)
    for key in (r"nc(1-3/(2T_*))",r"\lambda(\Delta_j+ncv_\star)",r"T_*\ge T_0"):
        assert compact(key) in compact(tex["k8increment"]), key
    order = ("power-grids", "power-widths", "vertical-words", "wiretie")
    positions = [tex["navigation"].index("fig:"+name) for name in order]
    assert positions == sorted(positions)
    assert tex["mirror"].index("fig:vertical-words") < tex["mirror"].index("fig:wiretie")
    assert r"\bar A_n" not in tex["k8filter"]
    # Check the matching law and both maps under the local matrix names.
    body, diagram = tex["mirror"].split(r"\art{fig:wiretie}", 1)
    diagram = diagram.split(r"\stoppic}", 1)[0]
    assert any(f"{a}'=Q_i-{a}" in compact(diagram) for a in ("A","R"))
    def matching_maps(name):
        # The second site acts on a column index, hence the transpose.
        right = "_{"+name+"'}"
        eq = name+"+"+name+r"'=v_iv_i^{\mathsf t}"
        for idx in (name,"{"+name+"}"):
            left = "L_"+idx
            for other in ("M"+right,"R"+right):
                tests = (name+"'=Q_i-"+name, left+"=[I_d"+name+"]", other+"=["+name+"'I_d]",
                         left+other+r"^{\mathsf t}="+eq)
                if all(compact(t) in compact(body) for t in tests):
                    return True
        return False
    assert any(matching_maps(name) for name in ("A","R"))
    return tex


def permute(p, word):
    target = [None] * len(word)
    for i, j in enumerate(p):
        target[j] = word[i]
    assert None not in target
    return tuple(target)


def inverse(p):
    return permute(p, range(len(p)))


def arrays():
    # Enumerate the full format of A_n^+ at q=n=2. The centre has BOTH
    # a word and a permutation, in addition to the three triangle vertices.
    words = tuple(product(range(2), repeat=2))
    perms = tuple(permutations(range(2)))
    size = 0
    entries = []
    for y0, yq, z in product(words, repeat=3):
        for p0, a, b, c in product(perms, repeat=4):
            size += 1
            if p0 == a == b == c and y0 == yq and z == permute(p0, y0):
                entries.append((p0, y0, yq, z))
    assert (size, len(entries)) == (1024, 8)
    # Omitting the duplicate permutation at O leaves 512 slots.
    reduced = [(a, y, w, z) for y, w, z in product(words, repeat=3)
               for a, b, c in product(perms, repeat=3)
               if a == b == c and y == w and z == permute(a, y)]
    assert size // len(perms) == len(words)**3 * len(perms)**3 == 512
    assert Counter(reduced) == Counter(entries)
    assert len({(p, y) for p, y, *_ in entries}) == len(entries)
    moved = Counter((p, yq, wire) for p, _, yq, z in entries for wire in words if wire == z)
    assert moved == Counter((p, y, permute(p, y)) for p in perms for y in words)
    # Two digit positions at the same sites have independent choices.
    states=[(p,y) for p,y,*_ in entries]
    pairings=list(product(states,repeat=2))
    assert len(set(pairings)) == 64
    assert sum(a==b for a,b in pairings) == 8
    assert sum(a[0]!=b[0] for a,b in pairings) == 32
    assert permute((1, 0), (1, 0)) == (0, 1)
    assert permute((1, 0), (1, 4)) == (4, 1)

    # Compress equal copies of a permutation to a single summation variable.
    # The three-cycle detects the incorrect convention (pY)_i = Y_{p(i)}.
    assert permute((1, 2, 0), (0, 1, 2)) == (2, 0, 1)
    for n, counts in enumerate(((4, 2), (32, 8), (384, 48)), 1):
        words = tuple(product(range(2), repeat=n))
        perms = tuple(permutations(range(n)))
        values = [int(z == permute(p, y)) for p in perms for y in words for z in words]
        assert (len(values), sum(values)) == counts
        if n == 2:
            assert [i % 4 for i, x in enumerate(values) if x] == [0, 1, 2, 3, 0, 2, 1, 3]

    # A single list index i selects the permutation for ALL a words.
    # The input permutations and words are independent across copies.
    total = 0
    for q,n,a in ((2,1,1),(2,2,1),(3,3,1),(2,4,1),(2,2,3),(3,2,2),(2,3,2)):
        words = tuple(product(product(range(q), repeat=n), repeat=a))
        group = tuple(permutations(range(n)))
        choices = group[::2] + (group[0], group[-1])
        tuples = tuple(product(group, repeat=a))
        assert len(tuples) == factorial(n)**a
        got, centre, split = Counter(), Counter(), Counter()
        for rho, (i, p), y in product(tuples, enumerate(choices), words):
            sigma = tuple(tuple(r[j] for j in inverse(p)) for r in rho)
            z = tuple(permute(inverse(s), permute(r, w)) for s,r,w in zip(sigma,rho,y))
            u = tuple(map(inverse, sigma))
            got[i, y, z, u] += 1
            # f_i(rho) = u has u rho = (p,...,p). Use rho=1 as a check.
            assert all(tuple(left[j] for j in right)==p for left,right in zip(u,rho))
            if rho == (group[0],)*a:
                centre[i, y, z] += 1
            # Each site of S has the choice i and can undo the relabelling.
            # Applying f_i^{-1}(u) = u^{-1}(p,...,p) recovers rho.
            recovered = tuple(tuple(inverse(left)[j] for j in p) for left in u)
            assert recovered == rho
            split[i, y, z, rho, recovered] += 1
        listed = [(i, y, tuple(permute(p,w) for w in y))
                  for (i,p), y in product(enumerate(choices), words)]
        assert centre == Counter(listed)
        assert got == Counter((*entry, s) for entry in listed for s in tuples)
        assert split == Counter((*entry, r, r) for entry in listed for r in tuples)
        assert max(got.values()) == 1
        assert sum(got.values()) == len(choices)*q**(n*a)*factorial(n)**a
        total += sum(got.values())
    print(f"Vertical word tensors and wire contraction: {size} slots, {len(entries)} terms.")
    print(f"Numbered lists with independent copies: {total} tuples including repeated permutations.")


def symmetric(q, d):
    pairs = tuple(combinations_with_replacement(range(d), 2))
    for vals in product(range(q), repeat=len(pairs)):
        A = [0] * (d*d)
        for (i, j), x in zip(pairs, vals):
            A[i*d+j] = A[j*d+i] = x
        yield tuple(A)


def matrices(q, rows, small=False):
    """Use all symmetric blocks, or a closed pair of sublists for small examples."""
    d = len(rows[0])
    squares = [tuple(x*y % q for x in v for y in v) for v in rows]
    sub = lambda A, B: tuple((x-y) % q for x, y in zip(A, B))
    if small:
        # The illustrated pair of lists is H on the left and Q_1 + H
        # on the right. Multiplicities are checked separately from full blocks.
        H = {(0,) * (d*d)}
        for Q in squares:
            diff = sub(Q, squares[0])
            H = {sub(A, tuple(c*x for x in diff)) for A in H for c in range(q)}
        blocks = sorted(H)
        other = [tuple((x+y) % q for x, y in zip(squares[0], A)) for A in blocks]
    else:
        blocks = other = list(symmetric(q, d))
        assert len(set(blocks)) == q**(d*(d+1)//2)
    ix = {B: i for i, B in enumerate(other)}
    sig = [[ix[sub(Q, A)] for A in blocks] for Q in squares]
    # The examples allow arbitrary row lengths. For d = q^k the
    # number of base-q digits of 2d-1 is precisely k+1.
    a, x = 0, 2*d-1
    while x:
        a, x = a+1, x//q
    assert q**(a-1) < 2*d <= q**a
    pad = (0,) * (q**a-2*d)
    I = tuple(tuple(int(i == j) for j in range(d)) for i in range(d))
    left = [[I[x]+A[d*x:d*(x+1)]+pad for x in range(d)] for A in blocks]
    right = [[B[d*y:d*(y+1)]+I[y]+pad for y in range(d)] for B in other]
    for Q, s in zip(squares, sig):
        assert sorted(s) == list(range(len(blocks)))
        for i, j in enumerate(s):
            assert sub(Q, other[j]) == blocks[i]
            assert s[j] == i
            got = tuple(sum(u*v for u, v in zip(x, y)) % q for x in left[i] for y in right[j])
            assert got == Q
    return blocks, other, sig, left, right, a


def pair(sig, lwords, rwords):
    positions = defaultdict(list)
    for j, word in enumerate(rwords):
        for k, row in enumerate(word):
            positions[j, row].append(j*len(word)+k)
    p = []
    for i, word in enumerate(lwords):
        seen = Counter()
        for row in word:
            p.append(positions[sig[row][i], row][seen[row]])
            seen[row] += 1
    assert sorted(p) == list(range(len(p)))
    assert permute(p, sum(lwords, ())) == sum(rwords, ())
    return tuple(p)


def bundle(p, a):
    return tuple(a*j+k for j in p for k in range(a))


def direct(q, rows, left, right, a, L, R, p):
    """Interleave a words and map both indices at Q separately."""
    ell, d = len(L[0]), len(rows[0])
    pi = bundle(p, a)
    got = Counter()
    for src in product(range(q), repeat=len(pi)):
        values = []
        dst = tuple(x for col in zip(*(permute(p, src[j::a]) for j in range(a))) for x in col)
        assert dst == permute(pi, src)
        for word, maps in ((src, left), (dst, right)):
            for n in range(len(p)):
                x = 0
                for i in word[n*a:(n+1)*a]:
                    x = q*x+i
                values.append([(y, r[x]) for y, r in enumerate(maps[n//ell]) if r[x]])
        for entries in product(*values):
            idx, coeff = zip(*entries)
            got[idx] += prod(coeff)
    labels = sum(L+R, ())
    for out in product(range(d), repeat=len(labels)):
        assert got[out] % q == prod(rows[i][x] for i, x in zip(labels, out)) % q
    return d**len(labels)


def families(q, rows, ell, small=False, expand=False):
    blocks, _, sig, left, right, a = matrices(q, rows, small)
    h, u = len(rows), len(blocks)
    groups = defaultdict(list)
    for word in product(range(h), repeat=ell):
        groups[tuple(word.count(i) for i in range(h))].append(word)
    assert len(groups) == comb(ell+h-1, h-1)
    assert sum(map(len, groups.values())) == h**ell
    checked = coeffs = 0
    for alpha, words in groups.items():
        assert len(words) == factorial(ell)//prod(factorial(x) for x in alpha)
        multiplicity = Counter()
        for choices in product(words, repeat=2*u):
            L, R = choices[:u], choices[u:]
            p = pair(sig, L, R)
            multiplicity[p] += 1
            if expand:
                coeffs += direct(q, rows, left, right, a, L, R, p)
        assert sum(multiplicity.values()) == len(words)**(2*u)
        if len(set(rows)) == 1 and len(words) > 1:
            assert max(multiplicity.values()) > 1
        checked += sum(multiplicity.values())
    return checked, coeffs


def figure(tex):
    # Read the actual two words on each side and their arrow endpoints.
    fig = tex.split(r"\art{fig:wiretie}", 1)[1].split(r"\stoppic}", 1)[0]

    def fields(keys):
        pat = r"\\foreach\s+" + re.escape(keys) + r"\s+in\s*\{([^\n]+?)\}\s*\{"
        data, = re.findall(pat, fig)
        return [row.split("/") for row in data.split(",")]

    dots = fields(r"\x/\y/\i")
    assert len(dots) == 8
    assert fields(r"\y/\leftName/\rightName") == [
        ["91", "{0}", "{Q_1}"], ["28", "{I_2}", "{Q_2}"]]
    L, R = (tuple(int(i)-1 for _, _, i in sorted(part, key=lambda pt: -int(pt[1])))
            for part in (dots[:4], dots[4:]))
    assert L == (0, 1, 1, 0) and R == (1, 0, 0, 1)
    height = sorted({int(y) for _, y, _ in dots}, reverse=True)
    arrows = fields(r"\a/\b/\style")
    p = [None] * 4
    for y, z, style in arrows:
        i, j = height.index(int(y)), height.index(int(z))
        assert p[i] is None
        p[i] = j
        assert style in ("kept", "outside")
        assert (style == "kept") == (i//2 == j//2)
    rows = [(1, 0), (0, 1)]
    blocks, other, sig, _, _, a = matrices(2, rows, small=True)
    assert blocks == [(0, 0, 0, 0), (1, 0, 0, 1)]
    assert other == [(1, 0, 0, 0), (0, 0, 0, 1)]
    assert sig == [[0, 1], [1, 0]]
    assert tuple(p) == pair(sig, (L[:2], L[2:]), (R[:2], R[2:]))
    assert tuple(j+1 for j in p) == (2, 4, 1, 3)
    assert tuple(j+1 for j in bundle(p, a)) == (3, 4, 7, 8, 1, 2, 5, 6)
    print("Printed arrows: 2, 4, 1, 3. Bundled letters: 3, 4, 7, 8, 1, 2, 5, 6.")


def local_shifts():
    # The input at Q is the payload index i and g. The matrix may be
    # singular. Compare every coefficient, including every zero row.
    checked=0
    for q in (2,3):
        V=tuple(product(range(q),repeat=2))
        for form in ((1,1),(1,0)):
            face=[v for v in V if sum(a*b for a,b in zip(form,v))%q==1]
            Y=tuple(permutations(face))
            A=tuple(product(V,repeat=len(face)))
            J=tuple(product(range(2),repeat=len(face)))
            outputs=Counter()
            for g in A:
                # Build M with no access to y. Both I and Q retain g.
                M={(i,j):prod(int(r==t)+form[r]*u[t] for r,t,u in zip(i,j,g))%q
                   for i,j in product(J,J)}
                for y in Y:
                    x=tuple(tuple((a+b)%q for a,b in zip(v,w)) for v,w in zip(y,g))
                    assert g==tuple(tuple((a-b)%q for a,b in zip(v,w)) for v,w in zip(x,y))
                    outputs[x,g]+=1
                    vec={i:prod(v[r] for v,r in zip(y,i)) for i in J}
                    for j in J:
                        got=sum(vec[i]*M[i,j] for i in J)%q
                        assert got==prod(v[r] for v,r in zip(x,j))%q
                        checked+=1
            # For fixed x the outputs g are distinct. For fixed g the
            # tip need not be able to choose x without the order.
            assert max(outputs.values())==1
            assert Counter(x for x,g in outputs)==Counter({x:len(Y) for x in A})
            assert Counter(g for x,g in outputs)==Counter({g:len(Y) for g in A})
    print(checked, "translated tensor coefficients verified.")


def fixed_orders():
    # The row numbers used in the supply are all vectors of coordinate sum 1.
    seen=0
    for q,d in ((2,2),(2,3),(3,2),(3,3),(5,2)):
        rows=sorted((v for v in product(range(q),repeat=d) if sum(v)%q==1),reverse=True)
        blocks,other,sig,_,_,a=matrices(q,rows)
        u,s=len(blocks),len(rows)
        assert q*u*s==q**(d*(d+1)//2+d)
        if q==d==2: assert rows==[(1,0),(0,1)]
        indices=tuple(range(s))
        def word(i):return indices[i%s:]+indices[:i%s]
        for copy in range(q):
            l=tuple(word(i+copy) for i in range(u))
            r=tuple(word(2*i+copy)[::-1] for i in range(u))
            p=pair(sig,l,r)
            for a0,b0 in enumerate(p):
                left,right=blocks[a0//s],other[b0//s]
                Q=tuple((v+w)%q for v,w in zip(left,right))
                # Multiplication by the all-ones vector recovers the original row.
                row=tuple(sum(Q[j*d:(j+1)*d])%q for j in range(d))
                assert row==rows[l[a0//s][a0%s]]==rows[r[b0//s][b0%s]]
                seen+=1
        # log_2(h^s/s!)/s <= log_2 q + 2 by the central binomial coefficient.
        assert s**s <= 4**s*factorial(s)
    print('Normalised rows recovered on both sides',seen)


def matching():
    fixed_orders()
    local_shifts()
    # Keep the small word families, including zero and repeated rows.
    examples = [
        (2, [(1, 0), (0, 1)], 2, True),
        (2, [(0, 0), (1, 1)], 2, True),
        (3, [(1, 2), (2, 1)], 2, True),
        (3, [(1, 1), (1, 2)], 2, False),
        (5, [(2, 1), (1, 1)], 2, False),
        (2, [(1, 0)]*3, 3, True),
        (2, [(1, 0)], 1, True),
    ]
    pairs = coeffs = 0
    for q, rows, ell, expand in examples:
        n, c = families(q, rows, ell, small=True, expand=expand)
        pairs += n
        coeffs += c
    # The construction uses ALL symmetric blocks. Exercise all 2^16
    # choices in the nonconstant class on eight blocks over F_2.
    for q, rows, ell, expand in [(2, [(1, 0), (0, 1)], 2, False),
                                  (3, [(2,), (0,)], 2, True),
                                  (2, [(0,), (1,), (1,)], 2, True)]:
        n, c = families(q, rows, ell, expand=expand)
        if q == 2 and len(rows[0]) == 2:
            assert n == 2+2**16
        pairs += n
        coeffs += c
    # Test d = q and a = 2 on all h rows and all u blocks for two
    # primes. Each word omits the zero row and uses row 1 twice.
    # Extra small shapes test the minus sign on other odd fields.
    for q, d in [(2,2), (3,3), (3,2), (5,2), (2,3)]:
        rows = list(product(range(q), repeat=d))
        blocks, _, sig, _, _, a = matrices(q, rows)
        h, u = len(rows), len(blocks)
        if d == q:
            assert a == 2 and h*u == {2:32, 3:19683}[q]
        word = (1,) + tuple(range(1,h))
        def rotate(i):
            j = i%h
            return word[j:]+word[:j]
        L = tuple(rotate(i) for i in range(u))
        R = tuple(rotate(2*i+1)[::-1] for i in range(u))
        p = pair(sig, L, R)
        pi = bundle(p, a)
        assert len(pi) == a*u*h and sorted(pi) == list(range(a*u*h))
    print(f"Matching: {pairs} indexed pairs of lists, {coeffs} directly expanded coefficients.")


def counts_and_costs(guide):
    def sizes(n, h):
        if h == 1:
            yield 1
        else:
            for k in range(n+1):
                for v in sizes(n-k, h-1):
                    yield comb(n, k)*v

    for h in range(1, 9):
        counts = list(sizes(h,h))
        assert len(counts) == comb(2*h-1,h-1) <= 4**h
        assert sum(counts) == h**h
        # Pair adjacent groups, carrying an unpaired last group up one level.
        levels, groups = 0, len(counts)
        while groups > 1:
            groups = (groups+1)//2
            levels += 1
        assert levels == (len(counts)-1).bit_length() <= 2*h
    for n in range(1, 33):
        assert abs(sum(log(i) for i in range(1, n+1))-log(factorial(n))) < 1e-12
    # Arithmetic in bits per input letter, divided by log_2(q).
    values = re.search(r"\(([\d.]+)-([\d.]+)-([\d.]+)\)n\\log q=([\d.]+)n\\log q", guide)
    assert values
    witness, wire, original, net = map(F, values.groups())
    assert F(1,600) * (2*300 + F(1,600)) > 1
    assert 600*net == 510 and 170*F(3,600) == net
    for size in range(1, 130):
        assert factorial(size) <= size**size <= 2**(510*size)
    assert (witness, wire, original) == (200-F(3, 20), 99, 100)
    assert witness - wire - original == net == F(17, 20)
    for T in range(3,44):
        H=T*T
        assert 6*T*(16*H+9*T**5)<60*T**6<(2*T)**6
        assert 2*H-F(3,2*T)-(H-1)-H==1-F(3,2*T)>1-F(2,T)


def list_prices():
    # Compare the two convex hulls by their boundary edges. A segment
    # has two copies of its edge in this perimeter convention.
    def edges(points):
        def chain(pts):
            h = []
            for c in pts:
                while len(h) >= 2:
                    a,b = h[-2:]
                    if (b[0]-a[0])*(c[1]-a[1]) > (b[1]-a[1])*(c[0]-a[0]):
                        break
                    h.pop()
                h.append(c)
            return h[:-1]
        order = sorted(set(points))
        hull = chain(order) + chain(order[::-1])
        return Counter(frozenset((a,b)) for a,b in zip(hull,hull[1:]+hull[:1]))

    def norm2(edge):
        a,b = edge
        return sum((x-y)**2 for x,y in zip(a,b))

    count = 0
    for H,E in product((3,F(19,4),19,100),(1,F(11,7),17,10**5)):
        H,E = F(H),F(E)
        A,O,B = (-3*E,0),(0,0),(3*E,0)
        I = [A,O,B]
        S = I+[(0,-4*E)]
        lam,W = 6*E,8*E
        assert list(map(norm2, edges(I).elements())) == [lam**2]*2
        assert sorted(map(norm2, edges(S).elements())) == [(5*E)**2]*2+[lam**2]
        assert (lam+10*E)/2 == W
        for t in (F(0),F(1,1000),F(1,8),F(1,2),F(1)):
            top = (0,t*H)
            for sites in (I,S):
                before, after = edges(sites), edges(sites+[top])
                if t == 0:
                    assert before == after
                    continue
                assert before-after == Counter([frozenset((A,B))])
                assert after-before == Counter([frozenset((A,top)),frozenset((B,top))])
                assert all(norm2(side) == (3*E)**2+(t*H)**2 for side in after-before)
            # Use a formal change delta of BOTH widths. L = log(n!),
            # m = log(number of choices), g = log(number of shifts).
            for a,ratio,L,m,g in product((1,2,5),(0,F(1,3),1),(0,3,8),(0,1,2),(0,1,7)):
                delta = ratio*t*H
                full = F(29,5)
                log_b = a*L
                listed = a*full+W*m+delta*log_b-(W+delta)*log_b
                assert listed == a*(full-W*L)+W*m
                bill = listed+(lam+delta)*g-(W+delta)*m
                assert bill-lam*g == a*(full-W*L)+delta*(g-m)
                # Discarding the extra copy of the choice on the lower
                # vertex before the read would lose (W-lam)*m.
                loss = listed+(lam+delta)*(g-m)-bill
                assert loss == (W-lam)*m and (loss>0) == bool(m)
                count += 1
    print(count, "top-edge list comparisons and cancellations verified.")


def grid_side_tests():
    # In units of half a score step, the j-th shift in either
    # direction costs 2j-1. Reuse neither, one, or both signs.
    def best(n):
        charges={(0,0)}
        for j in range(1,n+1):
            charges={(a+p-q,c+(p+q)*(2*j-1)) for a,c in charges
                     for p,q in product(range(2),repeat=2)}
        assert all(c>=a*a for a,c in charges)
        assert all((a,a*a) in charges for a in range(-n,n+1))
        return charges
    count=0
    for n in range(1,7):
        small,large=best(n),best(2*n)
        for (a,p),(b,q) in product(small,repeat=2):
            r,s=a+b,a-b
            assert abs(r)+abs(s)==2*max(abs(a),abs(b))
            assert (r,r*r) in large and (s,s*s) in large
            assert r*r+s*s==2*(a*a+b*b)<=2*(p+q)
            assert (r+s,r-s)==(2*a,2*b)
            count+=1
    # Compare the midpoint widths at every column end for each grid.
    from bisect import bisect_right
    matches=0
    for k in range(2,6):
        delta,n=F(1,k*k),k**3
        base=[delta*(2*i+1)/2 for i in range(n)]
        for ell in (F(1,17),F(1,2),F(3,4),F(1)):
            for ratio in (1,2):
                step=delta/(ratio*ell)
                row=[step*(2*i+1)/2 for i in range(ratio*n)]
                assert ell**2*step<=delta and ell**2*step*len(row)<=k
                assert step>=delta/2 and step*len(row)>=k
                for r in set(row+base+[k]):
                    a=step*bisect_right(row,r)
                    b=delta*bisect_right(base,r)
                    if r<=k:
                        assert abs(a-r)<=step/2 and abs(b-r)<=delta/2
                        assert ell**2*abs(a-b)<=delta
                    else:
                        assert ell**2*abs(a-b)<=k
                    matches+=1
    print(count,"paired score comparisons and",matches,"midpoint thresholds verified.")


    # Count selected entries twice. For steps 2*log(y/x) use the
    # exact powers (x/y)^(2i-1), including ties in both directions.
    ties=0
    for a,b in product((F(1,2),F(1,3),F(2,3),F(3,4)),repeat=2):
        cols=[a**(2*i+1) for i in range(6)]
        rows=[b**(2*j+1) for j in range(7)]
        H=sum(u+v>=1 for u in cols for v in rows)
        assert H==sum(sum(v>=1-u for v in rows) for u in cols)
        assert H==sum(sum(u>=1-v for u in cols) for v in rows)
        ties+=sum(u+v==1 for u in cols for v in rows)
    assert ties
    # Numerical checks for both grids in the bound. The proof
    # uses the double count without a test of irrational equality.
    from math import expm1, fsum
    f=lambda t:-log(-expm1(-t))
    for k in (16,17,21):
        delta,N=1/(k*k),k**3
        base=[f(delta*(j+0.5)) for j in range(N)]
        C=delta*fsum(base)
        assert C>=.25 and f(delta/4)<=k
        for ell,ratio in product((1/8192,1/17,.5,.75,1.),(1,2)):
            d,n=delta/ratio,ratio*N
            w=d/ell
            terms=[f((i+.5)*w) for i in range(n)]
            assert max(terms+base)<=min(N*delta,n*w)+1e-12
            H=sum(int(z/delta+.5) for z in terms)
            assert H==sum(int(z/w+.5) for z in base)
            if (k,ell,ratio)==(16,.75,2):
                assert H==161482
            assert abs(delta*H-fsum(terms))<=n*delta/2+1e-12
            assert abs(w*H-fsum(base))<=N*w/2+1e-12
            J=ell*d*fsum(terms)
            assert abs(J-ell*ell*C)<=ell*ell*w*delta*(n+N)/2+1e-12<=1/k+2e-12
    print(ties,"exact tied pairs and 30 numerical double counts checked.")


def side_tests():
    # The three unit sides do not exclude the maximum norm. Test the
    # printed obstruction directly, as formal coefficients of f(t).
    x,y=(F(1,2),F(1,2)),(F(1,2),F(-1,2))
    def J(v,d,n):
        l=max(map(abs,v))
        return Counter({d*F(2*i+1,2)/l:d*l for i in range(n)})
    left=J(tuple(a+b for a,b in zip(x,y)),2,2)+J(tuple(a-b for a,b in zip(x,y)),2,2)
    right=J(x,1,4)+J(y,1,4)
    right+=right.copy()
    assert left=={1:4,3:4} and right=={1:2,3:2,5:2,7:2}
    assert 4*(1+6)==28
    # Compare the maximum norm with the equilateral drawing. The
    # residual E is zero on the three sides but not identically zero.
    E=lambda i,j:max(i*i,j*j)-(i*i+j*j-i*j)
    assert E(1,0)==E(0,1)==E(1,1)==0 and E(1,-1)!=0
# A displacement is a change in three weights. Write it, up to
    # sign, as p+s, with p=a*e and s=b*h. Use (v,w) and (p,s).
    def add(a,b,t=1):
        return tuple(x+t*y for x,y in zip(a,b))
    def pair(z):
        v=tuple(-x for x in z) if sum(x<0 for x in z)>1 else z
        o,i,j=sorted(range(3),key=v.__getitem__)
        a,b=v[i],v[j]
        assert 0<=a<=b and v[o]==-a-b
        p,s,w=([0,0,0] for _ in range(3))
        p[o],p[i],s[o],s[j],w[i],w[j]=-a,a,-b,b,a,-a
        u=add(v,w)
        assert (u[o],u[i],u[j])==(-a-b,2*a,b-a)
        return v,tuple(w),tuple(p),tuple(s)
    assert pair((-5,2,3))==((-5,2,3),(0,2,-2),(-2,2,0),(-3,0,3))
    # These three norms have the same three unit sides. The first
    # is the maximum norm of the example. Each of the next two
    # defeats one proposed deletion from the finite grid argument.
    def err(z,kind):
        i,j=z[1:]
        if kind==0:
            return E(i,-j)
        if kind==1:
            length=max(map(abs,z))
        else:
            length=F(max(z)-min(z),2)
        return length**2-(i*i+i*j+j*j)
    steps=nonzero=0
    for q in range(1,12):
        grid=[(q-a-b,a,b) for a in range(q+1) for b in range(q-a+1)]
        diff={add(u,v,-1) for u,v in product(grid,repeat=2)}
        assert len(diff)==1+3*q*(q+1)
        for kind in range(3):
            value={z:err(z,kind) for z in diff}
            m=min(value.values())
            first=second=0
            for z in diff:
                v,w,p,s=pair(z)
                r=add(v,w)
                t=add(v,w,-1)
                u=add(p,s,-1)
                assert add(p,s)==v and value[z]==value[v]
                assert all(b in diff and max(map(abs,b))<=q for b in (v,w,p,s,r,t,u))
                assert all(0 in b and value[b]==0 for b in (w,p,s,t))
                assert err(tuple(F(a,q) for a in z),kind)==F(value[z],q*q)
                def residual(x,y):
                    return value[add(x,y)]+value[add(x,y,-1)]-2*(value[x]+value[y])
                assert residual(v,w)==value[r]-2*value[v]
                assert residual(p,s)==value[v]+value[u]
                first=max(first,residual(v,w))
                second=max(second,residual(p,s))
                steps+=1
                nonzero+=int(value[z]!=0)
            assert -first<=m and max(value.values())<=second-m
            if q>=2 and kind==1:
                assert first==0<second and max(value.values())>0
            if q>=2 and kind==2:
                assert second==0<first and m<0
    assert nonzero
    print(steps,"oriented displacements,",nonzero,"nonzero errors and two strict obstructions.")


def chord_scales():
    # Original lengths are in units of 1/D. Use steps 1/(4D).
    # In units of 1/(4D²) the margin is D.
    choices=Counter()
    for D in range(1,6):
        n=4*D
        for L,U,p,q,r,s in product(range(D+1),repeat=6):
            if L+U<max(p+s,q+r)+1:
                continue
            if any(2*max(z)>sum(z) for z in ((L,p,q),(L,r,s),(U,p,r),(U,q,s))):
                continue
            offsets=[(n-2*j)*L+n*(p-q) for j in range(n+1)]
            j=max(i for i,A in enumerate(offsets) if A>=0)
            A=offsets[j]
            assert 0<=A<=2*D
            x,y=j*L,(n-j)*L
            lo=lambda a,b:max(abs(n*a-x),abs(n*b-y))
            hi=lambda a,b:(n-j)*a+j*b
            for u,v in product(range(lo(p,q),hi(p,q)+1),range(lo(r,s),hi(r,s)+1)):
                if not abs(u-v)<=n*U<=u+v:
                    continue
                d0,d2=x+u-n*p,y+u-n*q
                e0,e2=x+v-n*r,y+v-n*s
                assert d2-d0==A and min(d0+e2,d2+e0)>=4*D
                if min(d0,d2)>=D:
                    choices[1]+=1
                else:
                    assert min(e0,e2)>D
                    choices[3]+=1
                choices["tie"]+=x==y
    assert choices[1] and choices[3] and choices["tie"]
    print("Balanced divisions by selected site and ties",dict(choices))
    # Entries in sixths. Enumerate monotone two-chord lists by their
    # endpoint constraints, without assuming a Euclidean drawing.
    cases=switches=0
    m=3
    seq=[t[::-1] for t in combinations_with_replacement(range(7),m+1)]
    for c,e in product(seq,repeat=2):
        j=min(range(m),key=lambda i:c[i]-c[i+1])
        assert m*(c[j]-c[j+1])<=6
        for a,y in product(range(1,6),repeat=2):
            if a<y or a+y>6 or c[-1]+e[-1]<a+y:
                continue
            for b in range(1,7):
                g=min(a+b-c[0],y+b-e[0])
                if g<=0 or (a+y)*b>y*c[-1]+a*e[-1]:
                    continue
                assert y*(a+c[j]-b)>=a*(y+b-e[j])>=a*g>=y*g
                assert min(a+c[j]-b,a+b-c[j],b+c[j]-a)>=g
                cases+=1
                switches+=int((c[0]-e[0])*(c[-1]-e[-1])<0)
    assert switches
    print(cases,"chord systems,",switches,"strict changes of longer chord.")


def parallel_segments():
    # Only the affine identities are being tested. No Euclidean metric is used.
    grid={(a,b) for a in range(5) for b in range(5-a)}
    def mix(u,v,t):
        return tuple(x+t*(y-x) for x,y in zip(u,v))
    count=0
    for u,v,r in product(grid,repeat=3):
        l=tuple(z+y-x for x,y,z in zip(u,v,r))
        if l not in grid:
            continue
        for t in (F(1,5),F(1,2),F(4,5)):
            p,q=mix(u,r,t),mix(v,l,t)
            assert mix(p,q,t)==mix(u,l,t)
            assert tuple(y-x for x,y in zip(p,q))==tuple(y-x for x,y in zip(r,l))
            count+=1
    print(count,"parallel displacements and division points checked.")


def placement_tests():
    # Each triangle has rational coordinates and rational side lengths.
    # Use the actual triangle. Also stress-test its map against nearby lengths.
    count=0
    sub=lambda p,q:tuple(x-y for x,y in zip(p,q))
    norm2=lambda u:sum(x*x for x in u)
    triangles=[(3,0,4,4,5,5),(6,3,4,5,5,8),(4,-5,12,13,15,16)]
    for tri,g,eps in product(triangles,[F(1,40),F(1,20)],[F(1,50),F(1,2),F(1)]):
        a,x,y,b,c=(F(i,tri[-1]) for i in tri[:-1])
        assert b*b==x*x+y*y and c*c==(x-a)**2+y*y
        assert min(y,a*y/b,a*y/c)>=g/2
        sites=[(0,0),(2,-3),(-2,3),(F(3,2),F(1,2)),(2,-3)]
        B=max(abs(u)+abs(v) for u,v in sites)
        N=16*B//g+1
        k=4*N//eps+1
        xi=(eps/(2*N))**2
        f={}
        for u,v in sites:
            t=(F(1,4)+(u-v*x/y)/(a*N),F(1,4)+v/(y*N))
            assert all(F(1,8)<=s<=F(3,8) for s in t)
            f[u,v]=tuple(F(s*(2*k)//1,2*k) for s in t)
            ds,dt=sub(t,f[u,v])
            assert norm2((a*ds+x*dt,y*dt))<=F(1,k**2)
        assert 2*F(N,k)<=eps/2
        assert all(min(u,v)>=0 and u+v<=1 and (u*(2*k)).denominator==(v*(2*k)).denominator==1 for u,v in f.values())
        # Duplicate input positions read the very same pair of grid indices.
        assert len(f)==4
        for u,v in product(sites,repeat=2):
            s,t=sub(f[u],f[v])
            measured=norm2((a*s+x*t,y*t))
            assert measured==(a*s)**2+(b*t)**2+(a*a+b*b-c*c)*s*t
            assert N*N*xi==eps**2/4
        for da,db,dc in product([0,-xi/10],repeat=3):
            A,B1,C=a+da,b+db,c+dc
            assert max(A,B1,C)<=1 and A+B1+C-2*max(A,B1,C)>=g
            for u,v in product(sites,repeat=2):
                s,t=sub(f[u],f[v])
                ideal=norm2((a*s+x*t,y*t))
                measured=(A*s)**2+(B1*t)**2+(A*A+B1*B1-C*C)*s*t
                assert measured>=0 and abs(measured-ideal)<=xi
                # Compare the square roots without rounding either one.
                p,q=N*N*measured,norm2(sub(u,v))
                assert p+q-eps**2<=0 or (p+q-eps**2)**2<=4*p*q
                count+=1
    print(count,"exact distance checks on fixed placements, including repeated sites.")


def binary_fork(tex):
    # Check the drawn endpoints and both scales, independently of the caption.
    fig = tex.split(r"\art{fig:fork}",1)[1].split(r"\stoppic",1)[0]
    arrows = re.findall(r"\\draw\[[^]]*line width=[^]]*->\]\(0,0\)--\((\d+),(-?\d+)\);",fig)
    points = [(F(x)/72,F(y)/26) for x,y in arrows]
    assert points == [(1,-1),(1,3),(2,2)]
    assert tuple(a+b for a,b in zip(*points[:2])) == points[-1]
    strip = re.search(r"\\fill\[keptfill\]\((\d+),0\)rectangle\((\d+),84\);",fig)
    edge = re.search(r"\\draw\[accent,line width=2pt\]\((\d+),(\d+)\)--\((\d+),(\d+)\);",fig)
    assert strip and edge
    x1,y1,x2,y2=map(int,edge.groups())
    assert (x1,x2)==tuple(map(int,strip.groups()))
    for x,y,slope,sign in ((x1,y1,F(2,3),1),(x2,y2,F(4,3),-1)):
        assert F(x,45)-1==slope
        assert F(y,84)==(3-slope)/4==F(1,2)+sign*F(1,12)

    # One packet of the right interval realizes any given u. The lower bit is
    # computed in F_2. The signed identity generally fails over Z.
    checked=changed=0
    for Y,p,u in product(product(range(2),repeat=3),permutations(range(3)),product(range(2),repeat=3)):
        b=permute(p,Y)
        lower=tuple((x-v)%2 for x,v in zip(b,u))
        first=permute(p,tuple(x*v for x,v in zip(Y,permute(inverse(p),u))))
        for x,v,z in zip(first,u,lower):
            assert (x-z*v)%2==v*v%2==v
            changed+=x-z*v!=v*v
            checked+=1
    assert changed>0
    print("Binary fork, both endpoint fractions and",checked,"lane identities verified.")


def digit_supports():
    for B in (16,17,2**100):
        g, w, T = F(1, B**200), F(1, B**250), B**120
        cells = B**371
        D,span=2*cells+1, cells*w
        assert span==B**121 and D+3==2*cells+4
        assert 2*g>w and (1+span+g)/(2*g) <= B**330
        assert B**5000*g/2 > B**4
        tiny=F(1,B**5996)
        assert g/2+tiny < g*(1-tiny)
        assert tiny<F(1,8*B**2)
        # A pair of tails contributes at most span**(-2).
        assert 2*(g+F(1,span*span))<=F(3,B**200)
        sigma, gamma = F(1, B**45), F(1,B**60)
        # The inner wedge lies wholly in the rectangular band.
        for s,u in product((1,F(4,3),2),(0,gamma,2*gamma,1,T-1,T,T+1)):
            r=s*u
            region=1<=max(s,r/T)<=2
            if u<=T:
                assert region and max(s,r/T)==s
                if u>=2*gamma:
                    assert r>=gamma*(1+sigma)*s
            if not region:
                assert r>T
        # Saturate the common upper bounds on the number of labels and cuts.
        # At Q_row=m*H0 the row term is maximal. Measure in units of 1/H0.
        H0=B**5000
        for m in (2,5,2**16):
            for r,labels in ((m,1),(4*m-3,m)):
                split=F(2+labels,m)+2*cells**2*(F(r+1,2*m)+1)
                assert split+F(1,2)<=8*cells**2 and 8*cells**2*B**200<=H0
        assert F(5,B**200)<F(1,2*T)
        # Two integral losses, quadrature and completion, and the mirror.
        assert gamma*(T-1)>=1 and gamma**2==F(1,T)
        assert 2*gamma**2+gamma**2+gamma**2+F(3,T)<=F(8,B**120)
        assert 8*gamma/sigma+3*gamma <= F(1,B**2)
        # At the last estimate the copy site contributes an extra V_*, even
        # though the negative site already holds each total before the split.
        for m in (2,5,2**16):
            v0,h=32*m,m**10
            assert (v0+h)-(v0-h)==2*h
            assert 2*h-(h-v0)==v0+h <= 2*m**10 < m**60
    print("Both fan ranges, polygon boundaries and remaining margins checked.")


def fixed_length():
    # Evaluate k on exact rational inputs. Keep d, h, u and n symbolic
    # here. The separate small examples below test the later powers.
    for m,N,P0 in ((1,5,1), (4,12,2**128)):
        radii=[(N-j+P0+1)**40 for j in range(m,N)]
        assert all(a>b for a,b in zip(radii,radii[1:]))
    for radii in ([23,17,16,4],[19,19],[256]):
        B0=radii[0]
        T,H=B0**3000,B0**6000
        k=(2*T)**6
        assert H==T*T and 6*T*(16*H+9*T**5)<60*T**6<k
        for B in radii:
            assert B**120 <= T and B**5000 <= B**6000 <= H
        # The exact natural exponent in OnePeriod.exponentAt.
        assert k == 64*B0**18000
        M=H-F(2,3*T)
        assert 16*H+9*T**5<(H-F(1,2*T)-M)*k
        assert 2*M-(H-1)-H == 1-F(4,3*T)>1-F(3,2*T)

    for q,k in ((2,1),(2,2),(2,3),(3,1),(3,2),(5,1)):
        d = q**k
        a,h,u = k+1,q**d,q**(d*(d+1)//2)
        n = u*h
        assert q**(a-1) < 2*d <= q**a
        assert n == q**(d*(d+1)//2+d)
        if (q,k) == (2,1):
            assert (a,d,h,u,n,comb(2*h-1,h-1)) == (2,2,4,8,32,35)
        s=h//q
        assert q*u*s==n
        for lam,H,t in product((6,17),(3,9),(0,7,F(21,4))):
            # x, y and g prices in formal log units. ms = log(s!), j = log h.
            for ms,j,delta,W in product((3,9),(1,3),(0,H),(lam,lam+2,lam+7)):
                log_m=2*q*u*ms
                bill=F(a*t+W*log_m+(lam+delta)*2*n*j-(W+delta)*log_m,2*n)
                assert bill-lam*j==F(a*t,2*n)+delta*(j-F(ms,s))
        # Historical multiplicity-class estimate, retained for regression.
        # Test the normalization with formal values of log h and t_n.
        for lam,H,j,t in product((6,17),(3,9),(2,5),(0,7,F(21,4))):
            block = F(a*t+2*u*h*lam*j, 2*u)
            row = (block+2*h*(lam+H))/h
            assert row-lam*j == F(a*t,2*n)+2*(lam+H)
    for B,n,w in product((2,3,8),(1,2,11),(0,1,F(23,3))):
        H,T=8**6000,8**3000
        cutoff=B**120
        base=8*H*w+n*H
        quote=8*H*w+n*(H+1-F(3,2*T))
        assert quote-base==n*(1-F(3,2*T))>=n*(1-F(3,2*cutoff))>n*(1-F(2,cutoff))
        # In bits, 5 B^(-200) natural units cost at most 10 B^(-200).
        assert quote-base-n*(F(10,B**200)+F(1,2*cutoff))>=n*(1-F(4,cutoff))
    print("Fixed length, list price per row and the digit margins checked.")


if __name__ == "__main__":
    tex = manuscript()
    arrays()
    figure(tex["mirror"])
    matching()
    counts_and_costs(tex["permutations"])
    list_prices()
    fixed_length()
    grid_side_tests()
    side_tests()
    parallel_segments()
    chord_scales()
    placement_tests()
    binary_fork(tex["k8filter"])
    digit_supports()
