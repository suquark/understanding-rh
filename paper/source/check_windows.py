"""Finite checks of the prime lists, shifted masks, charges and digit bands."""
# The proof uses base two. Additional parameters exercise the general
# identities with odd primes and large integers.
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from bisect import bisect_left, bisect_right
import re
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, exp, expm1, fsum, isclose, isqrt, log, prod
from paper_test import pieces

# Tie numerical checks to the active manuscript. Whitespace and wrapping may vary.
for name, formulae in {
    'ordered': (r's_*=1/(32mb^3)',r'[s_*,Q_is_*]'),
    'digit-proof': (r'ps\inL',r'1\les/t\le1+\tau',r'W_i(y)\ge16my'),

    'walk': ('(F_j-G_j-|d|\\rho_j)_+',
         'L(s,v)\\geW_j(s)+\\delta_{ip}',
         's\\inN_i,\\v\\in\\R',
         '\\rho_j>0',
         '\\Gamma_j\\ge0',
         'd(c_j(a-e)+\\rho_je)/\\kappa',
         'F_j+dc_j,\\qquadG_j+d(c_j-\\rho_j)',
         '|z^{(j)}|\\exp(-\\Gamma_j-c_j)+\\exp(-\\rho_j)<1',
         '\\sum_pn_{ip}d_p\\logp\\ge\\Gamma_j',
         'R(0)\\preceqR(\\Delta)+\\epsilon',
         '0\\lew_{ip}\\len_{ip}d_p\\logp',
         '\\lambda=u/\\kappa',
         'R_p\\preceqR(0)+\\lambdaC_p',
         'C_p=(\\logp)h_p(p-1)d_p',
         'W_p=\\max_i(B_i+uw_{ip})',
         '\\max(0,W)-B_i',
         'B_i=f_i-H=\\min(f_i,f_i+G-f_*)',
         'B_i\\leW',
         'uw_{ip}\\len_{ip}\\beta_p',
         '\\binomae(z^{(j)})^{a-e}',
         '\\exp(-(\\Gamma_j+c_j)(a-e)-\\rho_je)',
         '\\frac1\\lambda\\left(\\sum_pb_p-Mb_{-\\alpha}\\right)',
         '\\sum_p(\\HH(A)-\\PP_p(A))\\le\\lambda\\log\\|A\\|_1',
         'Mr_{-\\alpha}(A)\\le\\sum_pr_p(A)+\\lambdaC',
         r'r_{-\alpha}(A)\ler_*+\epsilon/2+\frac{\alpha}{\kappa}\Big(C+\sum_pC_p\Big)',),
    'opening': (r'\ceil{(\logx)/c}-1',r'q^jz_i<x\leq^jz_{i+1}',r'\log(z_{i+1}/z_i)',r'\alpha\lel<d\le\delta',r'2CU_*+1',r'|\mathcalE_e|_{\log}=\logF_e',
                r'F_e<2^{C_0}',r'F_e\leb^2=2^{2t}'),
    'k8layout': (r'q^{e_i-j}x\inL',r'L=\overline{I_e^+}',r'\log(d/l)',r'|L|_{\log}=c'),
    'k8sensors': (r'V_*s-h_*l',r'h_*\min(s-l,R-s)',
                  r'V_*\log(R/l)+\sum_\pmd_\pm\log(d_\pm/h)',
                  r'48}{b^{93}',r'2048n/m^3',r'5bd',r'P=b/X',r'R(d)',r'hR/d_-',r'\le x-1'),
}.items():
    text = ''.join(pieces[name].split())
    for token in formulae:
        assert ''.join(token.split()) in text, (name, token)


# Half-open periods determine the cell at every shared endpoint.
# Test negative periods, nonuniform subdivisions and both choices of q.
for q,z in ((2,(1,F(3,2),2)),(2,(1,F(9,8),F(7,4),2)),
            (3,(1,F(4,3),F(5,2),3))):
    cells=[(F(q)**j*l,F(q)**j*u,i,j)
           for j in range(-4,4) for i,(l,u) in enumerate(zip(z,z[1:]))]
    for l,u,i,j in cells:
        for x in ((l+u)/2,u):
            assert [(a,k) for v,w,a,k in cells if v<x<=w]==[(i,j)]
            for h in range(-2,2):
                y=F(q)**(h-j)*x
                assert F(q)**h*z[i]<y<=F(q)**h*z[i+1]
example=[(F(1),F(3,2)), (F(3,4),F(1))]
assert [i for i,(l,u) in enumerate(example) if l<1<=u]==[1]

def orders(P, Q, m):
    """One piece, with a separate multiplicity for each prime present."""
    if P & Q:
        raise ValueError("The two prime sets overlap on this piece.")
    return {p: m for p in P} | {p: 1 for p in Q}


def coefficients(row):
    return {p: n * F(p-1, p*p) for p, n in row.items()}


assert coefficients(orders({5}, {7}, 3)) == {5:F(12,25),7:F(6,49)}
assert coefficients(orders({7}, {5}, 3)) == {7:F(18,49),5:F(4,25)}
try:
    orders({7}, {7}, 5)
except ValueError:
    pass
else:
    raise AssertionError("A prime was counted twice on one piece.")

# At three consecutive pieces each prime is absent, used once, or used m times.
# There are 2*2^3-1 ways for one prime to avoid switching between 1 and m.
primes = (7, 11, 13)
switches = tested = 0
for labels in product((0, 1, 5), repeat=9):
    rows = [orders({p for p,k in zip(primes,labels[i:i+3]) if k==5},
                   {p for p,k in zip(primes,labels[i:i+3]) if k==1}, 5)
            for i in range(0,9,3)]
    assert tuple(row.get(p,0) for row in rows for p in primes)==labels
    switches += any({1,5} <= {row.get(p,0) for row in rows} for p in primes)
    tested += 1
assert tested == 3**9 and switches == tested-(2*2**3-1)**3
print('Multiplicity tables:', tested, 'with changes across pieces:', switches)

# Compare the integer threshold with a direct product over divisibility
# events. Include the empty product, an exact tie, and nontrivial ratios.
def period_products(primes):
    D = prod(p*p for p in primes)
    U = prod(p**(D//p-D//(p*p)) for p in primes)
    direct = prod(p for i in range(1,D+1) for p in primes if i%p == 0 and i%(p*p))
    assert U == direct
    return D, U

signs = set()
for P,Q,m in [((),(),1), ((3,),(5,),2), ((5,),(7,),2), ((3,5,7),(),2),
              ((),(3,5),2), ((5,),(3,),2)]:
    q = 2
    DP,UP = period_products(P)
    DQ,UQ = period_products(Q)
    D = DP*DQ
    coeff = coefficients(orders(set(P),set(Q),m))
    direct = prod(p**int(D*a) for p,a in coeff.items())
    assert all((D*a).denominator == 1 for a in coeff.values())
    for R in (F(1), F(257,256), F(17,16), F(3,2)):
        L = (2*R.denominator)**D * UP**(m*DQ)*UQ**DP
        U = (q**m*R.numerator)**D
        assert L == (2*R.denominator)**D * direct
        assert (L >= U) == (F(2,q**m)**D*direct >= R**D)
        signs.add((L>U)-(L<U))
assert signs == {-1,0,1}


def paid(v0,h,left,end,k,u,v):
    """Integrate the shortfall in units of h, as constant + log(ratio)."""
    power, row = v0+h,v0-h
    f = lambda s: power*s-h*k*left
    g = lambda s: row*s+h*end
    gap = lambda s: (power*s-min(f(s),g(s)))/h
    x = (end+k*left)/2
    assert k*left <= u <= x <= v <= end and u<v and f(x)==g(x)
    assert k*left/u+end/v==2
    constant,ratio=F(0),F(1)
    for a,b in ((u,x),(x,v)):
        if a==b:
            continue
        # Recover the affine line from its two values, then integrate it.
        slope = (gap(b)-gap(a))/(b-a)
        bias = gap(a)-a*slope
        assert slope.denominator==1
        for s in (a,(a+b)/2,b):
            assert 0 < v0*s <= min(f(s),g(s)) <= power*s
            assert gap(s)==slope*s+bias==max(k*left,2*s-end)
        constant += bias*(1/a-1/b)
        ratio *= (b/a)**int(slope)
    assert constant==0 and ratio==(v/x)**2
    return ratio


def shifted_reads(m,b,bands):
    """Check one common shift of the maximum and a separate shift of each reference."""
    v0,h = 32*m,m**10
    cut = F(1,32*m*b**3)
    P = F(b,2*m*m*b**100)
    rise,loss=4*b*P,P/m**32
    assert 0<loss<rise<cut/2
    samples={F(0),cut/2}
    for l,R in bands:
        x=(l+R)/2
        assert l>=cut and x*h>loss
        samples.update((h*l/(h+v0),l,x/2,x-loss/(2*h),x,R,h*R/(h-v0)))
        # log((h+v0)/(h-v0)) <= 2v0/(h-v0)
        assert F(2*v0**2,h-v0)<=F(4*v0**2,h)
    lines=lambda l,R,x: ((h+v0)*x-h*l,(v0-h)*x+h*R)
    double=False
    for x in samples:
        old,new=[0],[0]
        for l,R in bands:
            f,g=lines(l,R,x)
            delta=max(0,f-g+loss)-max(0,f-g)
            assert 0<=delta<=loss and (x>(l+R)/4 or delta==0)
            old.append(max(0,min(f,g)))
            new.append(max(0,min(f+rise,g+rise-loss)))
            if l<=x<=R:
                assert min(f,g)>=v0*x
            else:
                assert min(f,g)<=v0*x
        assert 0<=max(new)-max(old)<=rise
        if x<=cut/2:
            assert max(new)==max(old)==0
        double |= sum(new)-sum(old)>rise
    return double


# The retained wire for k has the crossing of the original wire for 2k.
end_text=''.join(pieces['k8extraction'].split())
for key in [r'\xi_k=(R+kl)/2',r'h(R+2kl)/\kappa',r'Ql=R',
        r'2hb_\kappa(R)',r'c_i=\min(\beta_i,2\alpha_i)']:
    assert key in end_text, key
# Retain the previous calculation as an independent check on the same
# bound. Its intervals are no longer used in the column construction.
gain,divider,dilate=2,4,2
coefficient,weight=2,2

# Compare the closed shifted cells directly, including shared endpoints.
partitions = bit_intervals = 0
for J,t in ((11,1),(12,2),(35,3),(10,2),(6,100)):
    b,m = 2**t,2**(J*t)
    v0,h=32*m,m**10
    edges = [1+F(i,3) for i in range(4)]
    trial=range(-t,t) if t<=2 else (-t,0,t-1)
    for shifts in product(trial,repeat=3):
        cells=[(F(2)**a*l,F(2)**a*r) for a,l,r in zip(shifts,edges,edges[1:])]
        bands=[(l/(2*m),r/(2*m)) for l,r in cells]
        ordered=sorted(bands)
        assert all(x[1]<=y[0] for x,y in zip(ordered,ordered[1:]))
        assert prod(r/l for l,r in bands)==2
        assert all(2*m*l/F(2)**a==z and 2*m*r/F(2)**a==u
                   for a,(l,r),z,u in zip(shifts,bands,edges,edges[1:]))
        for l,R in bands:
            assert paid(v0,h,l,R,1,l,R)==(2*R/(R+l))**2
            # At a translated endpoint the displacement can take us outside
            # the cell. The affine read must still supply the tag.
            for z,x in product((l,R),(1-F(4*m,m**160),1+F(4*m,m**160))):
                y=z*x
                W=v0*y+h*min(y-l,R-y)
                assert W>=v0*y-h*abs(y-z)>(v0-1)*y>=16*m*y
        if t<=3:
            double=shifted_reads(m,b,bands)
            if shifts==(0,0,0):
                assert double  # charging every read separately exceeds a single rise
        partitions+=1

    # A single arithmetic interval serves every late bit.
    Q=m*m
    left=F(1,32*m*b**3)
    R=Q*left
    assert left < F(1,16*m*b) < 2*b < R
    assert Q==2**(2*J*t)
    assert not shifted_reads(m,b,[(left,R)])
    ratio=F(1)
    for j in range(2*J*t):
        k=2**j
        u=(R+gain*k*left)/divider
        factor=paid(v0,h,left,R,k,u,dilate*u)
        assert factor==((R+weight*k*left)/(R+k*left))**coefficient
        current,retained=(R+k*left)/2,(R+2*k*left)/2
        assert factor==(retained/current)**2
        assert retained<=R
        ratio*=factor
        assert ratio==((R+2*k*left)/(R+left))**2
        bit_intervals+=1
    assert ratio==paid(v0,h,left,R,1,left,R)==(2*R/(R+left))**2
    assert ratio<=R/left
    r=4*m-3
    for B in (2**128,m**40):
        xi=(F(1,2)-F(1,B**4))/r
        high=F(1,2)-(m-1)*xi+F(3,B**10)
        assert xi/b>F(1,16*m*b) and high*b<2*b

# The fixed intervals [1,2] and [2,4] are not enough for this payment.
# On [1,2] the first normalized shortfall is 1. Its integral is 1/2,
# greater than 2 log(6/5) by log(1+x) <= x.
assert F(1,2)>2*F(1,5)
assert paid(1,4,F(1),F(4),1,F(3,2),F(3)) == F(6,5)**2
assert paid(1,4,F(1),F(4),2,F(2),F(4)) == F(4,3)**2
print("Shifted closed partitions, late bit payments:",partitions,bit_intervals)

# The displayed three-cell test, followed by the analogous ternary case.
# Compute the eight affine pieces independently of the plotted heights.
for q,chi in ((2,F(1,8)),(3,F(1,4))):
    eta=F(1,16**2)
    mesh=[1+i*chi for i in range(9)]
    assert mesh[-1] == q
    slopes=[1-2*q*eta+i*eta*chi for i in range(8)]
    values=[1-2*q*eta-eta]
    for slope in slopes:
        values.append(values[-1]+slope*chi)
    a,b=mesh[4:6]
    def gap(x):
        lines=[y+m*(x-z) for z,y,m in zip(mesh,values,slopes)]
        return max(lines)-lines[4]
    assert [gap(a+i*chi)/(eta*chi**2) for i in range(-2,4)]==[3,1,0,0,1,3]
    for i in range(32,225):
        x=F(i,64)
        excess=gap(x)
        assert (excess==0)==(a<=x<=b)
        assert (excess<eta*chi**2)==(a-chi<x<b+chi)
        assert (excess==eta*chi**2)==(x in (a-chi,b+chi))
    if q==2:
        assert (a,b)==(F(3,2),F(13,8)) and gap(F(7,4))==eta/64
        assert a/(a+b)==F(12,25)==F(1,2)-F(1,50)
    else:
        assert (a,b)==(2,F(9,4)) and gap(F(5,2))==eta/16
        assert a/(a+2*b)==F(4,13)


def value(line, x):
    a, b = line
    return a*x + b

def up(line, w):
    a, b = line
    return (a, b + w)

def probes(lines, points):
    """One point in every affine cell, and every endpoint, including both tails."""
    xs = set(points)
    for (a,b), (c,d) in combinations(set(lines), 2):
        if a != c:
            xs.add(F(d-b, a-c))
    xs = sorted(xs)
    return [xs[0]-1, *xs, *((a+b)/2 for a,b in zip(xs, xs[1:])), xs[-1]+1]

def shifted_mask(knots, amplitudes):
    # f=x-3, g=9-x intersect at S=6. The value at the peak is 3.
    a = F(1, 8*max(1, len(knots)))
    d, e, peak, amplitude = F(1), F(12), F(6), F(8192)
    t = [d] + knots + [e]
    delta = min(d/4, (peak-t[-2])/4, min((y-x)/5 for x,y in zip(t,t[1:])))
    n = len(t) - 1
    shifts = [a*delta*r/2 for r in amplitudes]
    assert len(shifts) == n and all(0 <= x < a*delta for x in shifts)
    assert t[0]-3*delta > 0 and t[-2]+3*delta < peak
    assert len(knots)*a*(e-d+6*delta) + max(shifts) < 2
    f, g = (F(1), F(-3)), (F(-1), F(9))
    lines = [(1-a*(n-1-i), -3+a*sum(knots[i:])) for i in range(n)]
    raised = [up(line,x) for line,x in zip(lines,shifts)]
    row = up(g,shifts[-1])
    drop = a*delta/4
    lower = up(row,-drop)
    assert max(value(line,peak/2) for line in raised) < value(lower,peak/2)
    masks = []
    breakpoints = [0, peak/2, peak] + [x+h*delta for x in t for h in range(-3,4)]
    all_lines = [*lines,*raised,f,g,row,lower,(0,0)]
    for i in range(n):
        mask = [raised[i], row, (amplitude, -amplitude*(t[i]-2*delta)),
                (-amplitude, amplitude*(t[i+1]+2*delta))]
        assert mask[2][1] < min(0, mask[0][1], mask[1][1], mask[3][1])
        all_lines.extend(mask)
        all_lines.extend(up(line,-shifts[i]) for line in mask)
        masks.append(mask)
    pts = probes(all_lines,breakpoints)
    for x in pts:
        W = min(value(f,x),value(g,x))
        F0 = max(value(line,x) for line in lines)
        F1 = max(value(line,x) for line in raised)
        base = max(0,min(F0,value(g,x)))
        plus = max(0,min(F1,value(row,x)))
        ref = max(0, value(f,x)-value(g,x))
        assert max(0,F0-value(g,x)) == ref == max(0,F1-value(row,x))
        assert plus >= base >= max(0,W)
        if plus > base:
            winners = [i for i,line in enumerate(raised) if value(line,x)==F1]
            for i in winners:
                assert t[i]-delta <= x <= t[i+1]+delta and 0 < plus-base <= shifts[i]
        lowered = max(0,min(F1,value(lower,x)))
        increase = max(0,F1-value(lower,x))-ref
        assert 0 <= increase <= drop*(x>peak/2)
        assert lowered <= plus
        assert max(F0-value(g,x),0) == max((F0-3)-(value(g,x)-3),0)
        assert min(F0-3,value(g,x)-3) <= 0
        recovered = base
        for i,mask in enumerate(masks):
            y = min(value(line,x) for line in mask)
            if t[i]-delta <= x <= t[i+1]+delta:
                assert y == min(value(raised[i],x),value(row,x))
            if t[i]-3*delta <= x <= t[i+1]+3*delta:
                assert y <= W+2
            else:
                assert y <= -1
            assert y-shifts[i] <= base
            if shifts[i]:
                recovered = max(recovered,y)
        assert recovered == plus
    return len(pts)

def degrees():
    # Independent local shares on the three rising pieces.
    shares = [(F(1,4),F(3,4),F(0)),(F(0),F(1),F(0)),(F(2,7),F(0),F(5,7))]
    # The common height bound and additional logarithmic allowance.
    u, base = F(3,1000), F(23,7)
    M=len(shares[0])
    t = u/M
    assert comb(5,5-2)==10
    count = 0
    for a in product(range(6),repeat=3):
        D = sum(a)
        for E in range(D+1):
            k = D-E
            for b in [F(1),F(1,2),F(1,2**80)]:
                H=base+b+16
                total=0
                for v in range(M):
                    delta=[u*H*s[v] for s in shares]
                    total+=sum(x*d for x,d in zip(a,delta))-E*delta[-1]
                assert total==u*H*k
                amount=t*(base*k+b*D)
                assert total/M-amount==t*(16*k-b*E)
                assert total/M-amount+t*b*E==16*t*k
                count+=1
    return count


count = samples = 0
for knots in [[], [F(5)], [F(3),F(5)], [F(9,4),F(7,2),F(21,4)]]:
    for weights in product([F(0),F(1,2),F(1)], repeat=len(knots)+1):
        samples += shifted_mask(knots,list(weights))
        count += 1
print('Shifted masks:',count,'exact probes:',samples,'degree charges:',degrees())


def initial_read(A,B,m):
    assert 1 < B/A <= 2
    S,L=(A+B)/2,(B-A)/8
    W=lambda x:x/2-S*abs(x-S)/L
    assert W(S)==S/2 and W(A)==A/2-4*S<0 and W(B)==B/2-4*S<0
    u,v=S-L/16,S+L/16
    for x in (u,S,v):
        assert W(x)>=x/2-S/16>3*x/8
    assert (v-u)/B==(B-A)/(64*B)>=(B-A)/(128*A)
    return S,L,u,v


def direct_cells():
    # The right endpoint fixes the primes. Closing each cell then
    # covers the full gap, including its left endpoint.
    from math import gcd
    b,X,m=2,2,1024
    cells=[(F(2)**e*(1+F(i,4)),F(2)**e*(1+F(i+1,4)))
           for i,e in enumerate((-1,0,-1,0))]
    primes=(2,3,5,7)
    records=[(p,L*X/p,R*X/p) for p in primes for L,R in cells]
    knots=sorted({F(1,b),F(b)}|{x for p,a,z in records for x in (a,z) if 1<=x*b<=b*b})
    assert len(knots)-1<=2*len(cells)*X*b*b+1
    bad=[]
    for l,d in zip(knots,knots[1:]):
        P=tuple(p for p,a,z in records if a<d<=z)
        assert len(set(P))==len(P)
        assert all(a<=l<d<=z for p,a,z in records if a<d<=z)
        D,U=period_products(P)
        k=(m+32*10)*D
        g=gcd(k,m)
        if U**(m//g)>2**(k//g):bad.append((l,d,sorted(P)))
    assert bad==[(F(1,2),F(4,7),list(primes))]
    assert prod(d/l for l,d,P in bad)==F(8,7)
    for l,d,P in bad:
        S,L,u,v=initial_read(l/X,d/X,m)
        for p in P:
            assert any(a<=p*l/X<p*d/X<=z for a,z in cells)
    # Additional comparison with Lean. Check its gap margins for extreme shifts
    # and both outside marks, allowing repeated representations.
    count=0
    for b,X in ((2,2),(4,1)):
        C,U=X*b**4,X*b*b
        t=b.bit_length()-1
        marks={F(1,b),F(b)}
        for j,i,p in product(range(-t,t),range(C+1),range(2,U+1)):
            a=F(2)**j*(1+F(i,C))*X/p
            assert a==F((C+i)*2**(t+j),b**5*p)
            if 1/b<=a<=b:marks.add(a)
        marks=sorted(marks)
        assert all(z.denominator<=b**5*U for z in marks)
        for l,d in zip(marks,marks[1:]):
            assert (d-l)/l>=F(1,b**11*U**2)
            count+=1
    for m in (4,5,2**28,2**200):
        for A in (F(1,m**4),F(1),F(m)):
            for x in (F(1,m**128),F(1,m**5),F(1,2),F(1)):
                initial_read(A,A*(1+x),m)
    return count


def primes_to(R):
    return [p for p in range(2,R+1)
            if all(p%d for d in range(2,isqrt(p)+1))]


def prefix_scan():
    # Compare the running maximum with every open interval. A jump at
    # a prime endpoint may change the answer, so use exact rational powers.
    passed=set()
    count=cuts=0
    for L,R in ((2,3),(2,8),(4,11),(8,16),(9,19)):
        primes=primes_to(R)
        E=R**2
        k={p:E*(p-1)//(p*p) for p in primes}
        assert all(k[p]*p*p<=E*(p-1)<(k[p]+1)*p*p for p in primes)
        V={j:prod(p**k[p] for p in primes if L<p<=j) for j in range(L,R)}
        peak=0
        for j in range(L,R):
            peak=max(peak,F(V[j],j**E))
            for M in (1,2,3,4,8,32):
                ok=peak*(M*(j+1))**E<=V[j]*(M+1)**E
                assert ok==all(V[i]*(M*(j+1))**E<=V[j]*((M+1)*i)**E for i in range(L,j+1))
                if (L,R,M)==(2,3,3):
                    assert not ok and peak*(M*j)**E<=V[j]*(M+1)**E
                passed.add(ok)
                cuts+=1
        for y,z in combinations([F(i,3) for i in range(L*3,R*3+1)],2):
            i,j=y//1,-(-z//1)-1
            assert L<=i<=j<R and z/y<=F(j+1,i)
            P=[p for p in primes if y<p<z]
            assert P==[p for p in primes if i<p<=j]
            assert V[i]*prod(p**k[p] for p in P)==V[j]
            count+=1
    assert passed=={False,True}
    return cuts,count


def last_grid(speed,w,sigma):
    r=F(1,speed)
    omega=sigma/2**(w+6)
    step=omega*r/2
    K=-((omega-sigma)//step)
    def rising(x):
        return x/4-omega
    peak=rising(sigma)
    falling=(F(1,4)-2/r,2*sigma/r-omega)
    assert 0<peak<sigma/4
    assert value(falling,sigma)==peak and value(falling,sigma*(1+r/2))<0
    assert value(falling,sigma/2)-rising(sigma/2)==speed*sigma
    return omega,K,step,rising,falling


def certificates():
    # Regression check for the previous grid with narrower bands. At a knot z keep closed
    # membership, even if moving left or right leaves the original cell.
    b,m,w,sigma=2,16,1,F(1,128)
    speed=m**110
    omega,K,step,rising,falling=last_grid(speed,w,sigma)
    S,L,u,v=initial_read(F(1,4),F(1,2),m)
    r0=1+F(1,m**32)
    delta=F(1,m**100)
    assert (1-1/r0)/b>3*delta and 2*b/speed<delta
    assert 2*F(1,2)/speed<L/48
    cut=F(257,256)
    bands=[(r0,cut/r0),(r0*cut,b/r0),(u,v)]
    primes=primes_to(int(b/omega))
    order={1:set(),m:set()}
    count=outer=0
    # At 1/512 both 191 and 193 hit endpoints of the same retained band.
    # At r0/256 the prime 257 hits the left endpoint of the second cell.
    points=[omega,F(1,512),r0/256,omega+((S/257-omega)//step)*step,
            omega+(K//2)*step,sigma-step]
    for z in points:
        assert omega<=z<sigma and (z-omega)%step==0
        lo,hi=z*(1-F(2,speed)),z*(1+F(2,speed))
        assert 0<lo<z<z+step<hi
        if z+step==sigma:assert sigma*(1+F(1,speed))<hi
        seen=set()
        for j,(a,d) in enumerate(bands):
            start=bisect_left(primes,a/z)
            stop=bisect_right(primes,d/z)
            hits=set(primes[start:stop])
            assert hits=={p for p in primes if a<=p*z<=d}
            inner={p for p in hits if a<p*z<d}
            assert not seen&hits
            seen.update(hits)
            order[m if j<2 else 1].update(hits)
            count+=len(hits)
            if z==F(1,512) and j==2:assert hits-inner=={191,193}
            if z==r0/256 and j==1:
                assert 257 in hits-inner and a-delta<257*lo<a
                assert not any(l<=257*lo<=r for l,r in bands[:2])
            for x in (lo,hi):
                W=min(rising(x),value(falling,x))
                assert W<=x/4-omega
                if not hits:continue
                # The extreme primes bound the image of the whole certificate.
                for p in (min(hits),max(hits)):
                    assert p>m and abs(p*x-p*z)<=2*b/speed
                    if j<2:
                        assert a-delta<=p*x<=d+delta
                        assert 3*x/4+F(1,16*b*p)>W+omega
                        outer+=int(not a<=p*x<=d)
                    else:
                        assert abs(p*x-S)<L/12 and p*x>2*S/3
                        assert x/2-S*abs(p*x-S)/(p*L)>3*x/8>W+omega
    assert outer>0 and 257 in order[1]&order[m]
    return count,outer


print('Consecutive rational gaps:',direct_cells(),'prefix and open endpoint tests:',prefix_scan(),
      'closed hits and points requiring the enlarged cell:',certificates())


def long_grid(sigma,w,M):
    # Check the first and last intervals using exact rational arithmetic,
    # without listing all intermediate samples.
    omega,K,step,line,falling=last_grid(M,w,sigma)
    def knot(i):return min(sigma,omega+i*step)
    assert knot(0)==omega and knot(K)==sigma and knot(K-1)<sigma
    c=sigma/64
    G=lambda s:value(falling,s)
    assert c==2**w*omega and G(sigma)>c
    for j in range(w):
        assert (2**j)*omega<=c
    for s in (sigma/8,sigma/4):
        assert min(s/4-c,c)>=s/16
        assert s/4-2*c==(s-sigma/8)/4
    for i in sorted({0,1,K//2,K-2,K-1}):
        l,R=knot(i),knot(i+1)
        assert 0<R-l<=step
        for s in (l,(l+R)/2,R):
            assert line(s)<=G(s) and G(s)>=c
    for s in (F(-1),F(0),omega,sigma/2,sigma,2*sigma,100*sigma):
        read=max(G(s),min(s/4-omega,0))
        assert read>=0 and (read>=c or s>sigma)
    assert c/sigma==F(1,64)
    return w


def reference_fees():
    # Count each retained reference even when sites coincide. Only the
    # auxiliary k=1 rows belong to both the applied and retained systems.
    for sigma,kappa in product((F(1,4),F(1,2),F(3,4)),(1,2,4)):
        h,n,w=4,3,5
        left,R=F(1),F(4)
        hinge=lambda x: -log(-expm1(-float(x/kappa)))
        xi=[(R+k*left)/2 for k in (1,2)]
        retained=2*h*fsum(hinge(x) for x in xi) + n*w*hinge(sigma/8)/4
        series=[]
        for slope,x in [(2*h,y) for y in xi]+[(F(1,4),sigma/8)]*(n*w):
            a=float(x/kappa)
            terms=10000
            tail=exp(-(terms+1)*a)/((terms+1)*(-expm1(-a)))
            assert tail<1e-20
            series.append(float(slope)*fsum(exp(-d*a)/d for d in range(1,terms+1)))
        assert isclose(retained,fsum(series),rel_tol=3e-15)
        # Reconcile before and after projection, including output k=1.
        D1=series[0]
        before=D1+F(5,2)
        charged=(retained-D1)+n/64
        assert isclose(before+charged,retained+F(5,2)+n/64)
        assert not isclose(before+charged,retained+F(5,2)+n*w/64)
        assert not isclose(retained,fsum(series[:-n]))


reference_fees()
print('Common output interval and powers for every bit:',
      sum(long_grid(sigma,w,M) for sigma,M in ((F(1),4),(F(1,2**1300),2**60))
          for w in (1,2,3,17,64,256)))

def fees():
    # Use 1/2 < log 2 < 1 for the log lengths and e^(-8 log m)=m^(-8).
    for a in (4,64,2**138,2**512):
        C0 = 2**14*a
        for c in (F(1,2),F(1)):
            W0=a*c
            assert C0*c/128-1>W0+32
    # Check the mark separation and the exact count of trial intervals.
    # Retain the previous budget as a separate cross-check of the formal comparison.
    # At J=100000 check the exponents of the large powers without constructing them.
    for J in (215,100000):
        assert 4*J+215<=5*J and 60<=J and 2*J+101<=4*J
        assert 20*J-(2*J+101)>J and 20*J-1>2*J+95
        assert 11*J-20*J==-9*J
    for b,J in ((2,215),(4,220),(16,250),(2**20,500)):
        m = b**J
        X = m**2*b**100
        C, Ustar = X*b**4, X*b**2
        M = 32*C*Ustar
        assert b**11*Ustar**2<=m**5 and 2*C*Ustar+1<=m**5
        assert m<=Ustar and F(m*C+2*C*Ustar+1,M)<=F(m*C+4*C*Ustar,M)<=F(5,32)
        assert F(1,m**2)+F(5,32)<1
        assert 2*F(m*C+4*C*Ustar,M)<=F(5,16)
        P=F(b,X)
        short=F(m**5*b*X,m**8)
        aux=m**2*b**60
        assert P*(short+aux)==F(1,b**39)+F(b**2,m**3)
        for h in (20*(m.bit_length()-1),20*(m.bit_length()-1)+117):
            sigma=F(1,2**h)
            assert 0<sigma/2<P and 1/(2*b*X*sigma)>X>m
            for n in (1,4,31):
                for rho in (F(1),F(1,2**15)):
                    delta=sigma/2
                    DL=n*rho/(sigma/4)
                    DB=n*(short+aux)
                    both=delta*(DB+DL+4/P)/16
                    rest=(P-delta)*(DB+4/P)/16
                    assert both+rest==(P*DB+delta*DL)/16+F(1,4)<=F(n,2)+F(1,4)
                    assert both+rest+F(n,64)<=2*n+F(1,4)
                    assert P*DL/16>n
    # A common fee paid on each early row would exceed the budget.
    for b,J in ((2,215),(4,220),(16,250)):
        m=b**J
        small=F(1,32*m*b**3)
        cost=m*b*b*4*b/(small/2)
        assert cost==256*m*m*b**6
        assert cost+1<=m*m*b**60<cost*(m*m*b**104)
        assert 4*m**5*F(1,m**32)/(small/2)<=1
    print('Two-shift budgets and repeated-charge counterexamples verified.')

fees()

# The same sector is used on the two left sides. The two lists on the
# right may each change their maximizing sector.
trials = 0
for peak, step, mass, fee in product([F(1,8),F(2),F(7,3)], [F(1,257),F(1),F(4)], [F(0),F(1,3),F(7)], [F(3,4),F(4)]):
    theta = step/peak
    for original in (F(-5), F(0), F(11,13)):
        power = mass + F(9,2)
        row = F(9,2)
        stripped = original - peak*power + peak*row
        shifted = original + step*mass
        assert shifted + theta*stripped == (1+theta)*original
        for est in [F(-11),F(0),F(7,5)]:
            # The best common step requires at least this cost.
            actual = max(original, est)
            upper = max(original - peak*mass, est - peak*fee)
            slope = max(original + step*mass, est + step*fee)
            v = (slope - actual)/step
            assert actual <= upper + peak*v
            trials += 1
print('Two bounds on a fixed sector and the maximum over a pair', trials)

def group_rates():
    # F and G denote values of the two lines at a single argument.
    # Include ties of the old maxima and changes in the maximizing row.
    count=changed=simultaneous=0
    for vals in product(range(-2,3),repeat=6):
        f,g=vals[::2],vals[1::2]
        for c,d in ((0,1),(1,1),(3,2)):
            reads=[min(x,y) for x,y in zip(f,g)]
            raised=[min(x+c+d,y+c) for x,y in zip(f,g)]
            delta=[max(0,x-y+d)-max(0,x-y) for x,y in zip(f,g)]
            assert all(0<=v<=d for v in delta)
            assert all(y-x+v==c+d for x,y,v in zip(reads,raised,delta))
            increase=max([0]+raised)-max([0]+reads)
            assert 0<=increase and increase+sum(delta)<=c+len(reads)*d
            simultaneous += increase+sum(delta)>c+d
            changed += (max(reads)>0 and reads.index(max(reads))!=raised.index(max(raised)))
            if max(f)+c+d<0<min(g):
                assert increase==sum(delta)==0
            count+=1
    assert changed and simultaneous
    print("Groups, changes of best row and failures when only one reference is paid",
          count,changed,simultaneous)


group_rates()

# Keep the former scans as independent regression examples.
from check_selection import grids, sensors, exponents
grids(); sensors(); exponents()
