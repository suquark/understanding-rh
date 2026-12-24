"""Check the direct prime weight, its real pole and recovery from four observations."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from itertools import product
from math import ceil, factorial, gcd, prod
from functools import lru_cache
from paper_test import pieces

def compact(name):
    return "".join(pieces[name].split())

# Require the analytic main argument to use the mass in the opening section.
for name, formulae in {
    "lead": (r"d_p=\frac{p-1}{p^2}=\frac1p-\frac1{p^2}",),
    "opening": (r"D_P=\prod_{p\inP}p^2", r"U_P=\prod_{p\inP}p^{D_P/p-D_P/p^2}",
                r"\mathcalG(P)=\frac{\logU_P}{D_P}",
                r"G_e(s)\lec+32(\logm)/m", r"U_P^m\le(q^mm^{32})^{D_P}",
                r"5^{D_P}U_P\le8^{D_P}", r"\log(252/221)", r"[9/7,4/3]",
                r"12/11",r"|\mathcalE_e|_{\log}=\logF_e",r"F_e<2^{C_0}",r"2^{j'-j}p,p'",r"Xb^2(q-1)/C<1",r"2t<C_0",
                r"J\le2^{\floor{t/16}}",r"a=2^{138}",r"C_0=2^{14}a=2^{152}",r"200100(2^{154}+1)",
                r"J=\max(100000,\lceil26/\epsilon\rceil)",r"t=\max\{N,1+\ceil{C_0/\epsilon}\}",
                r"X=2^{(2J+100)t}"),
    "search": (r"F_e\leb^2<2^{C_0}",r"t>a"),
    'k8sensors': ('M=32CU_*',
         '\\sigma=2^{-H}',
         '\\omega=\\sigma\\,2^{-w-6}',
         '[A_H,B_H]=[1/(2bX\\sigma),2b/\\omega]',
         'A_H=2^{H-1-(2J+101)t}>X',
         'M=2^{5+(4J+206)t}',
         'l^{(m-1)d}\\left(\\prod_{l<p\\led}p\\right)^m\\ged^{(m-1)d}',
         'M(w+8+(2J+102)t)',
         '1-1/r>\\frac{\\logr}{r}>(1-1/m)\\logr',
         '[pA,pB]\\subseteqL',
         'N_S=[S-\\ell,S+\\ell]',
         'W_i(y)\\ge(32m-3)y\\ge16my',
         '\\logF_e/128',
         r'F(s)=s/4-\omega',
         r'G(s)=F(s)+2(\sigma-s)/r',
         r'u_i=\min(\sigma,l+iE)',
         r'N_i=[l,s_+]\cap[u_ie^{-r},u_ie^r]',
         r'\gamma\big(\sigma^2+s^2-(s-u_i)^2\big)',
         r'\lvert\log(s/u_i)\rvert\le|s-u_i|/l\ler/2',r'13\omega/32',r'0<\gamma\le\omega/(8\sigma^2)',
         r'W_S(ps)/p>3s/8',r'\log(v/u)-2/M',
         r'2(mC+4CU_*)/M\le5/16',
         r'(1-1/m)^2\left[mc+\frac{\logF_e}{128}\right]-\frac5{16}',
         '\\gemc+\\frac{\\logF_e}{256}-4>h+32',
         '2^{14}W_0',
         'h=wc',),
    "mixture": (r"P(s)=\sum_pd_p\logp\,p^{1-s}",r"w_pW(y_p)\leG_e(e^u)+1/m",
                r"|E|+1\le4tCU_*+3\leU_*^3",r"\lambda=8mb",
                r"C\lambda^2M_*^2=64b^{-88}<1/4",
                r"rC_0\log2",r"2^{C_0r},2^{2C_0r}",
                r"2rCU_*+2",
                r"S_j=\sum_{s\inE}Q(s)g^-_{ij}(s)",
                r"W(y_p)-W(L_{ij})\leA(L_{ij}+c)-A(L_{i+1,j}+c)",
                r"\zeta_*=1/(4tC)",r"2M_*\le1/(2m)",
                r"M_*U_*b/C=M_*/b\leM_*",r"\log(1+x)\gex/(1+x)\gex-2x^2"),
    "moments": (r"W_k(x)=\int_x^{x+c}f_{\alpha,k}(v)\,dv=P_k(\alphax_+)-P_k(\alpha(x+c)_+)",r"\frac{32\logm+3}{m}",r"B_k(\logs)\leG_e(s)+2/m",r"\alpha\delta^2(2x+3T)/36",r"t-2x-3T",r"|k-\alphaT|\let"),
    "radius": (r"e^{\lambdau}\frac{1-e^{c\lambda}}{1-z}P(1-\lambda)",r"r_\alpha=1+1/(2\alpha)",r"r_a=l(1-e^{c\lambda_a})/(\alpha(1-a))",
               r"P(s)=D(s)-D(2s)",r"=(\sqrtq-1)e^{u/2}",
               r"\lim_{\alpha\to\infty}\alpha\logR_\alpha",r"1-\operatorname{Re}\rho:\rho\in{\calZ}",
               r"\alpha\delta^2\ge36", r"\alpha\logR_\alpha\geJ/(2J+100)",
               r"\cos(\gammau+\phi)\ge1/\sqrt2",
               r"B_l(\logs)-c\le(32\logm+2)/m",r"\tfrac12D_l(u)\leB_l(u)-c+Me^{\alpha(R-1)u}R^{-l}"),
    "recovery": (r"B_k(0)-c=-(\sqrtq-1)r_\alpha^{-k-1}",
                 r"D=d_0d_2-d_1^2",r"P=\frac{d_0d_3-d_1d_2}{D}",
                 r"Q=\frac{d_1d_3-d_2^2}{D}")}.items():
    text = compact(name)
    for equation in formulae:
        assert equation in text, (name,equation)
assert r"\Lambda(" not in compact("moments")
assert r"\Lambda(" in compact("recovery")


def explicit_scales():
    # Store b, m and X as powers of two, using their exact integer
    # exponents. Even at N=1, it would be infeasible to expand X.
    a = 1 << 138
    C0 = 1 << 152
    assert a==1024*(1<<128) and C0==16384*a
    # At both ends of the short-scale branch even the entire interval fits.
    for J in (100000,100001):
        low=max(200,16*(J-1).bit_length())
        assert low<a and 8*J*low<a
        for t in (low,a-1,a,a+1,C0):
            if t<=a:
                assert 2*t<C0
            else:
                assert t>=a//(8*J)+1 and a<8*J*t
    count = 0
    for eps in (F(499,1000),F(1,3),F(1,4),F(26,100000),F(26,100001),F(1,10**7)):
        assert 0 < eps < F(1,2)
        J = max(100000,ceil(26/eps))
        assert J*eps >= 26 and (J==100000 or (J-1)*eps<26)
        # Test both branches of max and the tie. Work with integers
        # when multiplying the large constant by the rational epsilon.
        p,d = eps.numerator,eps.denominator
        threshold = 1+(C0*d+p-1)//p
        assert p*(threshold-2)<C0*d<=p*(threshold-1)
        for N in (1,threshold-1,threshold,threshold+1):
            t = max(N,threshold)
            assert t>=200 and t>=16*J and t>a and a<8*J*t
            assert (J-1).bit_length()<=t//16
            assert p*(t-1)>=C0*d
            H = J*t
            exponent = (2*J+100)*t
            assert exponent==2*H+100*t
            if eps==F(1,4) and N==1:
                assert t==2**154+1 and exponent==200100*(2**154+1)
                assert exponent==4569476212967401155196208359789503628643001591598500
                assert exponent.bit_length()==172
            assert divmod(exponent,2*J+100)==(t,0) and t>=N.bit_length()
            # b>=J^16 implies 32J<sqrt(b). Divide the comparison
            # b/m < X^(-1/2+eps) by the common positive exponent t.
            assert (32*J)**2 < J**16
            assert (2*J+100)*eps>51 and 1-J<(2*J+100)*(eps-F(1,2))
            count+=1
    return count


print('Exact binary exponents and both branches of the scale formula:',explicit_scales())

# Section 1.2 uses half-open cells. Reconstruct membership at every
# change and in each open piece, including the two ends of the domain.
def period(P):
    D = prod(p*p for p in P)
    return D, prod(p**(D//p-D//(p*p)) for p in P)

def repeated_product(P, D):
    return prod(p for j in range(1, D+1) for p in P if j%p == 0 and j%(p*p) != 0)

assert period(()) == (1, 1)
assert period((2, 3)) == (36, 2**9 * 3**8)
for P in [(), (2,), (3,), (2,3), (2,3,5), (2,3,5,7)]:
    D,U = period(P)
    assert U == repeated_product(P, D)
    for m,q in product((1,2,3,4), (2,3,5)):
        # Instead of taking logarithms, compare the rational powers
        # with an independently reconstructed period.
        assert (U**m <= (q**m*m**32)**D) == (F(U, q**D)**m <= m**(32*D))

# Two nontrivial outcomes for the threshold q^m m^32. Here q=2,m=2^j.
# Cancel a common factor of the two exponents before powering.
D,U = period((2,3,5,7))
outcomes = []
for j in (9,10):
    m = 2**j
    divisor = gcd(m, (m+32*j)*D)
    outcomes.append(U**(m//divisor) <= 2**((m+32*j)*D//divisor))
assert outcomes == [True, False]

Psmall = (2,3,5,7,11,13,17)
points = sorted({F(1),F(3,2)} | {F(y,p) for y in (9,18) for p in Psmall
                                    if 1 < F(y,p) < F(3,2)})
assert points == [1,F(18,17),F(9,7),F(18,13),F(3,2)]
def active(s):
    return tuple(p for p in Psmall if 9 < p*s <= 18)
rows = [active((a+b)/2) for a,b in zip(points,points[1:])]
assert rows == [(11,13,17),(11,13),(7,11,13),(7,11)]
assert [active(s) for s in points] == [rows[0], *rows]
@lru_cache(None)
def success(row):
    D,U = period(row)
    return 5**D * U <= 8**D


failures = [not success(row) for row in rows]
assert failures == [True, False, True, False]
assert prod(b/a for a,b,failed in zip(points, points[1:], failures) if failed) == F(252,221)
print("Period products, m^32 test and four exact prime intervals passed.")


# The plotted union has four steps. The original cells also share
# the endpoint 1, so their full list of probe points includes 12/11.
marks = {F(y,p) for y in (9,12,18) for p in Psmall}

def samples(left,right):
    assert points[0]<=left<=right<=points[-1]
    return sorted({left,right}|{v for v in marks if left<=v<=right})

def first_success(left,right):
    return next((s for s in samples(left,right) if success(active(s))),None)

left, right = F(9,7), F(4,3)
assert samples(left,right)==[left,right]
assert active(left)==(11,13) and active((left+right)/2)==active(right)==(7,11,13)
assert [success(active(s)) for s in samples(left,right)]==[True,False]
assert first_success(left,right)==first_success(left,left)==left
assert first_success((left+right)/2,right) is None
assert first_success(right,right) is None
assert first_success(points[0],points[-1])==F(12,11)
complete=samples(points[0],points[-1])
assert complete==sorted(points+[F(12,11)])
assert prod(b/a for a,b in zip(complete,complete[1:]) if not success(active(b)))==F(252,221)
# Mark sets include coincidences, strict and weak boundaries and singletons.
# A midpoint here is an independent reference value, never a probe.
count=0
probe_set=sorted(complete+[(u+v)/2 for u,v in zip(complete,complete[1:])])
for a in probe_set:
    for b in probe_set:
        if b<a:continue
        candidates=samples(a,b)
        direct=sorted(candidates+[(x+y)/2 for x,y in zip(candidates,candidates[1:])])
        for x in direct:
            v=next(y for y in candidates if x<=y)
            assert active(x)==active(v)
            assert all((x<=z)==(v<=z) for z in marks)
            count+=1
        assert (first_success(a,b) is None)==all(not success(active(x)) for x in direct)
print("Endpoint representatives:",count,"including the shared mark 12/11.")

# Strict integer test on the exact product over consecutive failed pairs.
def below_pow(c,x):
    n=x.numerator//x.denominator
    assert n>=0
    return n.bit_length()<=c
for c0 in range(1,12):
    k=2**c0
    for x in (F(0), F(k)-F(1,3), F(k), F(k)+F(1,3), F(2*k)):
        assert below_pow(c0,x)==(x<k)
    for t in range(1,8):
        full=F(2**(2*t))
        for a,b in product((F(1),F(k)-F(1,3),F(k),F(k+1),full),repeat=2):
            if max(a,b)>full:continue
            check=all(below_pow(c0,x) for x in (a,b))
            assert check == (max(a,b)<k)
            if 2*t<c0:assert check
            if 2*t==c0 and max(a,b)==full:assert not check
    assert not below_pow(c0,F(k)) and below_pow(c0,F(k,2))

# Crossing a common end changes the label of 11 without changing its mass.
def label(p,x):
    return next((i for i,(l,d) in enumerate(((9,12),(12,18))) if l<p*x<=d),None)
assert F(11*13,12**2)==F(143,144) and F(11*11,10*12)==F(121,120)
assert [label(11,x) for x in (F(13,12),F(12,11),F(11,10))]==[0,0,1]
for l,d in zip(complete,complete[1:]):
    for p in Psmall:
        assert label(p,(l+d)/2)==label(p,d)
        if p in active(d):
            L,R=((9,12),(12,18))[label(p,d)]
            assert L<=l*p<d*p<=R
# Extra marks preserve the product, even at failed intervals.
for extra in ((),(F(12,11),),probe_set):
    knots=sorted(set(complete).union(extra))
    assert prod(d/l for l,d in zip(knots,knots[1:]) if not success(active(d)))==F(252,221)
    assert prod(d/l for l,d in zip(knots,knots[1:]) if active(d)==())==1
assert not (2*(1<<151) < (1<<152))

# The smaller ratio examples exercise stopping at a last full bin,
# including a right endpoint equal to the prescribed upper bound.
for eps,end in ((F(1,5),F(3,2)),(F(1,8),F(9,8)**3),(F(1,100),F(3,2))):
    tau=1+eps
    u=F(1)
    full=0
    while u*tau<=end:
        sample=first_success(u,u*tau)
        assert sample is None or (u<=sample<=u*tau and success(active(sample)))
        u*=tau
        full+=1
    assert full and tau**full==u<=end<u*tau
print("The closed example has just one successful point, 9/7.")

# Check the two prime sets in the mass estimate on a common period.
# against a direct count on their common period, including empty lists.
for P,Q in [((),()), ((2,),()), ((),(3,)), ((2,),(3,)), ((5,), (2,3))]:
    Dp,Up = period(P)
    Dq,Uq = period(Q)
    D = Dp*Dq
    for m,q,Ri in product((1,2,5), (2,3), (F(1),F(7,6),F(3,2))):
        passed = (2*Ri.denominator)**D * Up**(m*Dq) * Uq**Dp >= (q**m*Ri.numerator)**D
        left = repeated_product(P,D)**m * repeated_product(Q,D)
        assert passed == (left >= (q**m*Ri/2)**D)
        if not P and not Q and (q,m,Ri)==(2,1,1):
            assert passed and left == (q**m*Ri/2)**D

# Work in units of log p. For x=p^-s the Euler series is x/(1-x).
# Compare both splits into omitted powers, term by term and in closed form.
for p in (2,3,5,7,11,13):
    mass = F(p-1,p*p)
    assert mass == F(1,p)-F(1,p*p)
    assert sum(j%p==0 and j%(p*p)!=0 for j in range(1,p*p+1)) == mass*p*p
    for s in range(2,9):
        x = F(1,p**s)
        expected = mass*F(1,p**(s-1))
        euler = x/(1-x)
        assert expected == euler - x/p - x*x/(1-x)
        assert expected == euler - x*x/(1-x*x) - x/p - x**3/(1-x*x)

# A formal variable t plays the role of y=alpha*(log p+u) at one endpoint.
# After cancelling exp(-y), sum_k z^k sum_{i<=k} y^i/i! = exp(zy)/(1-z).
# Verify the two endpoints independently and a translation by a third amount.
for y,c,u in product((0,1,3),(1,2),(0,2)):
    for k in range(16):
        def poly(v):
            return sum(F(v**i,factorial(i)) for i in range(k+1))
        def shifted(v):
            return sum(F(u**j,factorial(j))*sum(F(v**i,factorial(i))
                       for i in range(k-j+1)) for j in range(k+1))
        assert poly(y+u) == shifted(y)
        assert poly(y+c+u) == shifted(y+c)

# With h=sqrt(q), the residue of -D(2s) is -1/2 at s=1/2.
# Substitution s=1+alpha-alpha*z reverses the sign. Expanding 1/(z-r)
# reverses it again at the coefficient level.
for alpha,h in product((1,4,24,1000),(2,3,1000)):
    r = 1+F(1,2*alpha)
    assert 1+alpha-alpha*r == F(1,2)
    residue = F(-1,2)/(-alpha)*(1-h)/(1-r)
    assert residue == h-1
    coeff = [-residue/r**(k+1) for k in range(20)]
    assert -r*coeff[0] == residue and all(coeff[k-1]==r*coeff[k] for k in range(1,20))
for J in (100000,100001,10000000):
    delta = F(1,4*J+200)
    alpha = 36/delta**2
    kappa = F(J,2*J+100)
    assert delta*(2*J+100) == F(1,2)
    assert kappa == F(1,2)-F(50,2*J+100) <= alpha/(2*alpha+1)
    # Here y=x/T is the density variable. Use the two endpoints and both tails.
    for y,v in [(0,delta/6),(1-delta,delta/6),(1+delta,-delta/6),(4,-delta/6)]:
        assert abs(y-1)>=delta*(y+1)/3
        assert (y-1)*v+y*v*v <= -delta**2*(y+1)/36
        assert alpha*delta**2*(y+1)/36 >= y+1
    for quarter in range(24):
        x=F(quarter,4)
        nearest=(quarter+1)//4
        assert abs(nearest-x)+F(1,4)<=1
    # Outside the prime window, test the sharper one-prime series bound.
    for y,v in [(0,delta/6),(1-2*delta,delta/6),(1+2*delta,-delta/6),(4,-delta/6)]:
        assert abs(y-1)>=delta*(y+1)/2
        assert (y-1)*v+y*v*v <= -delta**2*(2*y+3)/36
        assert alpha*delta**2*(2*y+3)/36 >= 2*y+3
    b=3
    # Cancel m^2 against X before taking the power.
    assert F(b**10,b**100)==F(1,b**90)<F(1,2)

# d_j=2 Re(A xi^j). Compute directly in Q[i], without a recurrence.
def mul(z,w):
    a,b = z
    x,y = w
    return a*x-b*y,a*y+b*x
def observations(A,xi):
    d = []
    for j in range(4):
        d.append(2*A[0])
        A = mul(A,xi)
    return d
assert observations((1,0),(1,1)) == [2,2,0,-4]
checked = zeros = 0
for a,b,x,y in product(range(-2,3),repeat=4):
    if (a,b)==(0,0) or y==0:
        continue
    A,xi = (F(a,3),F(b,5)),(F(x,2),F(y,4))
    d = observations(A,xi)
    det = d[0]*d[2]-d[1]**2
    assert det == -4*(A[0]**2+A[1]**2)*xi[1]**2 < 0
    P = (d[0]*d[3]-d[1]*d[2])/det
    Q = (d[1]*d[3]-d[2]**2)/det
    assert P == 2*xi[0] and Q == xi[0]**2+xi[1]**2 and P*P < 4*Q
    checked += 1
    zeros += 0 in d
assert zeros > 0
print(f"Prime weights and real pole checked. Recovered {checked} pairs, {zeros} with a zero observation.")

# Check the two real-pole curves without using the plotting program. All
# endpoints below are integers. Logarithms have scale L, sums have scale Q.
from math import isqrt
import re

Lbits = 84
L = 1<<Lbits
Q = 1<<560
N = 1<<20
last = 200

def log_fraction(a,b):
    """Enclose 2 atanh(a/b) at scale L using nonnegative terms."""
    assert 0<=3*a<=b and b>0
    lo = (a*L)//b
    hi = (a*L+b-1)//b
    s = t = 0
    k = 1
    while hi>1:
        s += (2*lo)//k
        t += (2*hi+k-1)//k
        lo = lo*a*a//(b*b)
        hi = (hi*a*a+b*b-1)//(b*b)
        k += 2
    # The remaining powers have successive ratio at most 1/9.
    return s,t+3*hi

log2lo,log2hi = log_fraction(1,3)
assert L*2 < 3*log2lo <= 3*log2hi < 3*L

def log_int(n):
    k = n.bit_length()-1
    m = 1<<k
    lo,hi = log_fraction(n-m,n+m)
    return k*log2lo+lo,k*log2hi+hi

def coeffs_at_left(primes,squares):
    # exp(-24 log n) is rational. Enclose each weighted Poisson atom
    # and add it to the appropriate degree. n=p or p^2 respectively.
    lower = [0]*(last+1)
    upper = [0]*(last+1)
    for p in primes:
        n = p*p if squares else p
        if n>N:
            break
        l,h = log_int(p)
        m = 1 if squares else p-1
        x,y = (48*l,48*h) if squares else (24*l,24*h)
        den = L*p*p*n**24
        u = (Q*m*l)//den
        v = (Q*m*h+den-1)//den
        lower[0] += u
        upper[0] += v
        for k in range(1,last+1):
            u = ((u*x)>>Lbits)//k
            v = ((v*y)>>Lbits)//k+1
            lower[k] += u
            upper[k] += v
    return lower,upper

def mass(c):
    # At the other endpoint multiply the whole series by
    # 2^(-24) exp(24 log(2) z), then take cumulative differences.
    low,high = c
    a,b = [Q>>24],[Q>>24]
    for k in range(1,last+1):
        a.append(((a[-1]*24*log2lo)>>Lbits)//k)
        b.append(((b[-1]*24*log2hi)>>Lbits)//k+1)
    s = t = 0
    for k in range(last+1):
        rightlo = sum(a[i]*low[k-i] for i in range(k+1))//Q
        righthi = sum(b[i]*high[k-i] for i in range(k+1))//Q+1
        s += low[k]-righthi
        t += high[k]-rightlo
        assert 0<=s<=t
        yield F(s,Q),F(t,Q)

sieve = bytearray(N+1)
for p in range(2,isqrt(N)+1):
    if not sieve[p]:
        for j in range(p*p,N+1,p):
            sieve[j] = 1
primes = [p for p in range(2,N+1) if not sieve[p]]
assert len(primes)==82025 and sum(p*p<=N for p in primes)==172
r = F(49,48)
ell = F(log2hi,L)
tlo,thi = 20*F(log2lo,L),20*ell
assert 24*tlo > 201
tail = r**201*24*ell*thi*(24*thi)**200/(N**24*factorial(200)*(24-201/tlo))
assert tail < F(2,10**12)
profile = pieces["prime-profile"]
curves = re.findall(r"plot coordinates\s*\{([^}]*)\}", profile)
assert len(curves) == 2
assert r"(0,0.4142136)--(200,0.4142136)" in profile
assert (1+F("0.41421355"))**2 < 2 < (1+F("0.41421365"))**2
for squares,curve in enumerate(curves):
    points = [(int(i),F(v)) for i,v in re.findall(r"\((\d+),(\d+\.\d+)\)",curve)]
    assert [i for i,v in points] == list(range(last+1))
    estimates = mass(coeffs_at_left(primes,squares))
    for (k,value),(lo,hi) in zip(points,estimates,strict=True):
        if not squares:
            lo,hi = F(log2lo,L)-hi,F(log2hi,L)-lo
        lo,hi = r**(k+1)*lo,r**(k+1)*hi
        assert hi-lo < F(1,10**10)
        # Even after the infinite tail the rounding to five places is unique.
        assert value-F(1,200000) < lo-tail <= hi+tail < value+F(1,200000), (k,value,lo,hi)
    caption = ("0.5352","0.3772")[squares]
    assert caption in pieces["recovery"]
    assert F(caption)-F(1,20000)<lo-tail<=hi+tail<F(caption)+F(1,20000)
    if not squares:
        assert "(200,0.53521)--(200,.4142136)" in profile
        delta_lo = F("0.41421355") - hi - tail
        delta_hi = F("0.41421365") - lo + tail
        assert F("-0.12105") < delta_lo <= delta_hi < F("-0.12095")
        assert "-0.1210" in pieces["recovery"]
    print(f"Certified 201 rounded ordinates for {('the prime deficit','prime squares')[squares]}.")

from math import isqrt
# The first admissible block, both sides of later integer-square thresholds.
for C in (1,8,1<<152):
    for v in (2,3,32,2000):
        for t in (C*v*v,C*(v+1)**2-1):
            r=isqrt(t//C)
            assert r==v and 2*C*r<=t and r*r<=t
            assert 1+(r-1)<=isqrt(t)
            assert C*r*2-C*r==r*C
print('Block endpoints and common degree range passed.')

# Take phases in units of one turn. Include exact ties and phases near 1.
assert r"j=\floor{\phi/\theta+1/2}" in compact("radius")
for theta in (F(1,8), F(1,197), F(49,200), F(3,29)):
    for d in (8,29,197,400):
        for i in range(d):
            phi=F(i,d)
            step=(phi/theta+F(1,2))//1
            assert 0<=step<1/theta+1
            assert abs(phi-step*theta)<=theta/2<F(1,8)
# Both tails and the boundary of the sufficient separation condition.
assert r"\le-\delta^2(2x+3T)" in compact("moments")
for delta in (F(1),F(1,3),F(1,157)):
    for x,T in ((2+delta,2-delta),(2-delta,2+delta),(0,1),(7,0)):
        v=(-delta if x>T else delta)/6
        assert abs(v)<=F(1,6) and v+v*v<=1
        assert delta*(x+T)<=2*abs(x-T)
        assert 36*((x-T)*v+x*v*v)<=-delta**2*(2*x+3*T)
print('Degree rounding and both tail inequalities passed.')
