"""Recalculate the plotted pair, Jacobian scales and sector cutoffs in Section 10."""
from fractions import Fraction as F
from pathlib import Path
import os
import re

if not __debug__:
    raise SystemExit("Run Python with assertions enabled.")

src = Path(os.environ.get("PAPER_SOURCE", Path(__file__).parent))
def choose(primary, fallback):
    return (src / (primary if (src / primary).exists() else fallback)).read_text()

tex = choose("k8increment.tex", "estimate.tex")
nav = choose("navigation.tex", "navigation-line.tex")
marker = r"\art{fig:paired-saving}{\pic{}"
assert tex.count(marker) == 1 and nav.count(r"\getrefnumber{fig:paired-saving}") == 2
panel = tex.split(marker)[1].split(r"\stoppic}")[0]
left, right = panel.split(r"\begin{scope}",1)
for item in (r"I(Q')", r"S(2Q)/2", r"at(226,91){\(X_0\)}", r"\(S(2Q)/2-I(Q')\)", r"(7,66)rectangle(76.178,117)", r"\ge (1+\sigma)X_0",
             r"X_0=\gamma\psi(4/3)",r"\ge\sigma X_0", r"(0,57)rectangle(83.178,66)", r"(0,117)rectangle(83.178,120)",
             r"{No charge}", r"{Gain}", r"\log(4/3)", r"3/10"):
    assert item in panel, item
for item in (r"\partial_ry=\frac{s^2}{2|P|^3}",r"\dd\Lambda=\ddx\,\ddy/s",
             r"2\gammas\ler\leT_0s",r"y=u/(2\sqrt{1+u^2})"):
    assert item in "".join(tex.split()),item

def plotted(text):
    return [(F(a), F(b)) for a,b in re.findall(
        r"\\fill\[(?:accent|second)\]\(([\d.]+),([\d.]+)\)circle", text)]

s0 = F(4, 3)
assert plotted(left) == [(14 + 30*s0*t, 76 + 30*t*r) for r in (1,-1) for t in (1,2)]
assert s0**2 + 1 == F(5, 3)**2
x_width, y_height = map(F, re.search(r"rectangle\(([\d.]+),([\d.]+)\)",right).groups())
(x_pos,y_high),(x_lower,y_low)=plotted(right)
assert x_pos==x_lower and y_height == 120
assert (y_high-60,y_low-60)==(120*F(3,10),-120*F(3,10))
assert F(1,2)/F(5,3)==F(3,10)
assert r"\draw[draw=graphite](0,60)--(83.178,60)" in right
# At s=4/3 and r=1, check the vertical derivative against the area factor.
assert F(1,s0)*s0**2/(2*F(5,3)**3)==s0/(2*F(5,3)**3)

def log_interval(t, n=20):
    # log(t) = 2 atanh(z). Bound all discarded denominators by the first.
    z = (F(t)-1)/(t+1)
    lower = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    upper = lower + 2*z**(2*n+1)/((2*n+1)*(1-z*z))
    return lower, upper
for length, t in ((x_width,2), (x_pos,s0)):
    lo, hi = log_interval(t)
    assert length-F(1,1000) < 120*lo <= 120*hi < length+F(1,1000)
print("Four ray coordinates, the 3-4-5 triangle and rectangle coordinates checked.")

def psi(B,t):
    eta = F(1,B**2)
    chi = F(1,B**12)
    k = max(0,min(B**12-1,(t-1)//chi))
    return (1-4*eta)*t-eta+eta*chi*(k*(t-1)-chi*k*(k+1)/2)

compact=''.join(tex.split())
for item in (r'd_1(s)=B^{20}\min(s-1,2-s)_+',r'\Psi=\psi_+',
             r'f_X=\gamma\min\{\psi(s),B^{20}(s-1),B^{20}(2-s)\}',
             r'X_0=(f_X)_+=\gamma\min(\Psi,d_1)',
             r'r/s>-1/H_*>-g',r'L^-,R^-,X,U',r'b_\pi-u,u,b_\pi,u',
             r'XU-L^-R^--b_\pi=(X-U-L^-)U+L^-(U-R^-)+(U-b_\pi)^2',
             r'S(2P)/2\geX_0(s)(1+\sigma\ind_{J_2}(s))',
             r'v_\star\Phi(2P)=2(1+\sigma)X_0(s)',
             r'\gamma\ley<(1-\gamma)/2',r'r>-\gammas',
             r'X_0(s)/s\le\gamma',r'\sigmaX_0(s)/s\ge\gamma\sigma(1-6\eta)',
             r'\int(S-I)\dd\Lambda\ge\gamma\sigma(c/2-6\eta)-2\gamma^2'):
    assert item in compact, item


# Check the formal square identity before imposing any packet equalities.
# The actual permutation coordinate b is a bit. Formal factors range
# over the dual numbers in characteristic two, where U^2 need not be U.
def dual_product(x,y):
    return (x&y&1) | (((x&1)*(y&2)) ^ ((y&1)*(x&2)))

from itertools import product
for X,U,L,R,b in product(range(4),range(4),range(4),range(4),range(2)):
    lhs=dual_product(X,U)^dual_product(L,R)^b
    rhs=dual_product(X^U^L,U)^dual_product(L,U^R)^dual_product(U^b,U^b)
    assert lhs==rhs
assert dual_product(2,2)!=2

def input_depth(B,s):
    return max(0,min(psi(B,s),B**20*(s-1),B**20*(2-s)))/F(B**60)


boundary = 0
assert r'\mathcalB=\{P:1\le\rho(P)\le2\}' in compact
assert r'\ind_{\mathcalB}(P)\min(r_+,g_\pi(P))' in compact
assert r'\lambda=\gamma\sigma/(1-\gamma)\in(0,1)' in compact
assert r'(1-\lambda)\gamma+\lambda=v_\star' in compact
assert compact.count(r'\int(S-I)\dd\Lambda\preceq\lambda(\Delta_j/n+cv_\star)+3c/T_0')==1
assert r'\JJ(T_{j*}^V)-\Pi_j\succeqG_V-E' in compact
assert r"\int(S-I)\dd\Lambda=\int\big(S(2P)/2-I(P')\big)\dd\Lambda(P)" in compact
assert r"\gamma\sigma(c/2-6\eta)-8\gamma^2\preceq\lambda(\Delta_j/n+cv_\star)" in compact
# In the upper direction the input is sampled at the reflected point.
# Its partner has no inflow. The two occurrences of the density factor
# one half must cancel the doubling of the depth, not the net increment.
for coord in [r"(54,46)--(54,106)",r"(54,106)--(94,136)",r"{91,70,45}",r"(281,\y){\(0\)}"]:
    assert coord in panel
points = 0
for B in (16,17,23,31,256):
    eta = F(1,B**2)
    sigma, gamma = F(1,B**45), F(1,B**60)
    T, H = B**120, B**5000
    assert gamma*gamma == F(1,T)
    assert 4*sigma<F(1,B**26)
    assert gamma/sigma==F(1,B**15)
    assert r'\tfrac4\eta(t-1-\eta)' in compact and r'\tfrac4\eta(2-\eta-t)' in compact
    for t in (F(0),1+eta,1+2*eta,F(3,2),2-2*eta,2-eta,F(2)):
        s,q=2*t,2
        cut=(4*(t-1-eta)/eta,4*(2-eta-t)/eta)
        assert cut==(q*(s-2*(1+eta))/eta,q*(2*(q-eta)-s)/eta)
        if 1+2*eta<=t<=2-2*eta:
            assert min(cut)>=4

    v = gamma*(1+sigma)
    lam = (v-gamma)/(1-gamma)
    assert 0 < lam < 1 and (1-lam)*gamma+lam == v
    assert lam == gamma*sigma/(1-gamma)
    assert gamma*sigma/lam == 1-gamma
    for c in (F(2,3), F(3,4), F(1)):
        net=gamma*sigma*(c/2-6*eta)-2*gamma*gamma
        lower=net-3*c/T-2*gamma**2
        assert lower/lam-c*v >= (1-gamma)*(c/2-6*eta-8*gamma/sigma)-c*v
        assert (1-gamma)*(c/2-6*eta-8*gamma/sigma)-c*v >= c/2-7*eta
    x=input_depth(B,s0)
    assert x==gamma*psi(B,s0) and x>0 and 2*(1+sigma)*x<=2
    assert min(F(2),2*(1+sigma)*x)/2-x==sigma*x
    assert max(0,x-H)==0

    assert lam*v/2 <= F(1,T)
    # y=r/2 for a unit direction. Squaring tests the actual two endpoints.
    for y in (gamma,F(1,4),(1-F(1,T))/2):
        r=2*y
        assert 4*gamma**2*(1-r*r) <= r*r <= T*T*(1-r*r)
    edge = F(1,4*B**20)
    for s in (F(1),1+edge,1+8*edge,1+eta/4,1+eta,1+2*eta,s0,
              F(3,2),2-2*eta,2-eta,2-eta/4,2-8*edge,2-edge,F(2)):
        psi_s = psi(B,s)
        assert (1-6*eta)*s <= psi_s <= s
        X = input_depth(B,s)
        d1 = B**20*min(s-1,2-s)
        assert X == gamma*min(psi_s,d1) <= gamma*s
        if s in (1,2):
            assert X == 0
        if s in (1+edge,2-edge):
            assert X == gamma/4 < gamma*psi_s
        if s in (1+8*edge,2-8*edge):
            assert X == gamma*psi_s
        inner = 1+2*eta <= s <= 2-2*eta
        Xstar = X*(1+sigma*inner)
        assert Xstar-X == gamma*sigma*psi_s*inner
        # Both global depth bounds must refer to the same difference.
        g, H0 = F(1,B**200), B**5000
        for slope in (-g,0,g/3,g/2,2*g/3,g,2*g):
            r = slope*s
            a,b=2*r,2*(g*s-r)
            assert a+b==2*g*s and (a>=b)==(2*slope>=g)
            assert max(a,b)>=g*s
            if slope == g/2:
                assert a==b==g*s
            if slope<=0: assert a<=0
            if slope>=g: assert b<=0
            boundary += 1
        # y_0 <= gamma and y_1 >= (1 - 1/T)/2 by squaring positive sides.
        assert gamma**2/(1+4*gamma**2)<=gamma**2
        assert F(T*T,1+T*T)>=(1-F(1,T))**2
        assert X*(F(1,2)+gamma)-Xstar*(F(1,2)-F(1,2*T)-gamma) <= \
            -(Xstar-X)/2+3*gamma*s*(gamma+F(1,2*T))
        for slope in (F(0),F(3,B**200),F(7,B**200),gamma,2*gamma,F(3,4),F(1),T,T+1):
            r = s*slope
            # At Q=2P the last clause is at least 2s for all N>=0.
            phi = max(0,min(2*psi_s,4*(s-1-eta)/eta,4*(2-eta-s)/eta,2*s))
            assert 0 <= phi <= 2*psi_s
            if inner:
                assert phi == 2*psi_s
            if s == 1+eta or s == 2-eta:
                assert phi == 0
            # Use only the proved lower bounds, with 0 where none is needed.
            h = 2*v*psi_s if inner and 0<=slope<=T else 0
            # The output mask gives the bit with its carry. The carry
            # at vD must permit subtraction at the doubled argument 2P.
            carry_depth = 2*v*s
            bit_depth = min(v*phi,carry_depth)
            assert bit_depth == v*phi
            g = max(2*X,min(bit_depth,h))
            in_region = 1<=max(s,r/T)<=2
            saved = min(2*r,g)/F(2) if in_region else F(0)
            assert in_region or r>T
            ip = max(0,X-H*r)
            im = max(0,X-H*max(0,-r))
            cost = ip+im-saved
            if 2*gamma <= slope <= T:
                assert in_region and r >= Xstar
                assert ip == 0 and saved == Xstar and cost <= X-Xstar
            else:
                assert cost <= 2*X <= X-Xstar+3*gamma*s
            if s == s0 and r == 1:
                assert inner and X > gamma > F(1,T)
                assert ip == 0 and im == X and saved == X*(1+sigma)
                assert cost == -sigma*X
            points += 1
    assert (F(3,2)*gamma+gamma/2)*gamma==2*gamma**2
    assert 2*gamma**2+F(5,T) < F(8,T)
    assert 8*gamma/sigma+3*gamma <= eta
    for c in (F(1,2),F(1)):
        assert (1-gamma)*(c/2-6*eta-8*gamma/sigma)-c*v >= c/2-7*eta
print("Clipped profiles and reflected pairs",points,"right column bounds",boundary)


def mul(x,y):
    # Polynomial multiplication over F2. Bit k is the coefficient of T^k.
    z = 0
    while x:
        if x & 1:
            z ^= y
        x, y = x >> 1, y << 1
    return z


assert mul(2,2) == 4 != 2  # The formal variable is not an actual bit.
for X in range(8):
    for U in range(8):
        for L in range(8):
            for R in range(8):
                gap = mul(X,U) ^ mul(L,R) ^ mul(U,U)
                assert gap == mul(X ^ U ^ L,U) ^ mul(L,U ^ R)
                if X ^ U == L and U == R:
                    assert gap == 0
print("Formal two-product replacement checked on 4096 polynomial inputs.")

def clipped(r,C,q):
    return max(F(0),r-C)-max(F(0),r-q*C)


def check_saved_region():
    # The original polygon contains the points 2P. Its positive integer
    # dilations by powers of q may share a boundary but no open interval.
    nrows=seams=leaks=0
    for q in (2,3,5):
        for i in range(6):
            left=2*q**i
            for s in (left,F(left*(q+1),2),left*q):
                present=[j for j in range(7) if 2*q**j<=s<=2*q**(j+1)]
                assert i in present
                if len(present)==2:
                    assert present[1]==present[0]+1 and s==2*q**present[1]
                    seams+=1
                else:
                    assert len(present)==1
        C=F(6)
        for J in (0,1,2,4):
            for r in (F(0),F(1,10),C/q**J,C,C+1,q*C,q*C+1):
                for g in (0,r/2,r,r+1,q*C+3):
                    z=min(r,g)
                    assert 0<=z<=r and clipped(r-g,C,q)==clipped(r-z,C,q)
                    saved=sum((clipped(q**j*r,C,q)-clipped(q**j*(r-z),C,q))/q**j
                              for j in range(J+1))
                    def boundary(x):
                        return max(0,x-C/q**J)-max(0,x-q*C)
                    assert saved==boundary(r)-boundary(r-z)
                    if r<=q*C:
                        assert saved>=z-C/q**J
                    else:
                        leaks+=saved<z-C/q**J
                    nrows+=1
    assert seams and leaks
    print("Telescoping, seams and failures outside the price cutoff",nrows,seams,leaks)


check_saved_region()

# Check the comparison for both signs of r, including the two edges of
# the band.  The narrower continuous lower bound is the one used in Lean.
for a in (r'2r',r'2(gs-r)',r'C=(2,-2/g)',r'r\gegs/2',
          r'2\gammas\ler<(T_0-1)s',r'1+3\eta\les\le2-3\eta',
          r'(1-6\eta)(c-5\eta)(1-\eta)/2\gec/2-6\eta'):
    assert a in compact,a
cases = 0
for B in (16,17,31,256):
    H,T=B**5000,B**120
    e,v,tau=F(1,B**2),F(1,B**60),F(1,B**45)
    beta=1-6*e
    # Positive slopes u have y^2=u^2/(4*(1+u^2)). The bounds use
    # exact rational squares, including the cutoff of the lower loss strip.
    assert 1<=v*(T-1) and 3*v<=e
    def height_sq(u):
        return F(u*u,4*(1+u*u))
    assert height_sq(2*v)<=v*v
    assert height_sq(v)<=(v/2)**2
    assert height_sq(T-1)>=((1-v)/2)**2
    assert (v-(-v/2))+(F(1,2)-(1-v)/2)==2*v
    assert (1-v)/2-v>=(1-e)/2
    # Graphic exaggeration respects the 3:1 ratio of the lost heights.
    assert (120-117)*3==66-57
    assert (60-57)*2==66-60 and 117-66==60-3*(120-117)
    for slope in [v,2*v,T-1]:
        assert height_sq(slope) < F(1,4)

    for c in [F(1,2),F(1)]:
        assert beta*(c-5*e)*(1-e)/2 >= c/2-6*e
    for s in (F(1), 1+e, 1+2*e, 1+3*e, s0, 2-3*e, 2-2*e, F(2), F(3)):
        x=input_depth(B,s)
        for slope in (0,v/(2*H),v/4,v/2,v,2*v,3*v,F(3,4),T-2,T-1,T,T+1,2*T/s,2*T/s+1,T*T):
            for sign in (-1,1):
                r=sign*s*slope
                # This is boostPart evaluated at 2P.
                bonus=max(F(0),min(2*v*tau*beta*s,2*(s-1-2*e),2*(2-2*e-s),
                                8*r-2*v*s,2*T*s-2*r))/2
                if bonus:
                    assert 1+2*e<s<2-2*e and 0<r<T*s and bonus<=tau*x
                cost=max(0,x-H*max(0,-r))
                band=1<=max(s,abs(r)/T)<=2
                saved=min(max(r,F(0)),x+bonus) if band else F(0)
                assert all(isinstance(vv,(int,F)) for vv in (s,r,x,bonus,cost,saved))
                if cost:
                    assert 1<s<2 and -v*s<r
                good = 1<=s<=2 and 2*v*s<=r<(T-1)*s
                error = 1<=s<=2 and -v*s<r and not good
                gain = good and 1+3*e<=s<=2-3*e
                if good:
                    assert band and saved>=cost
                if gain:
                    assert bonus==v*tau*beta*s and saved-cost>=v*tau*beta*s
                assert saved-cost >= int(gain)*v*tau*beta*s-int(error)*v*s
                cases+=1
print("Fixed midpoint, clipped support, inner rectangle and reflection",cases)
