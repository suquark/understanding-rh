"""Check the direct prime weight, its real pole and recovery from four observations."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from itertools import product
from math import factorial
from paper_test import pieces

def compact(name):
    return "".join(pieces[name].split())

# Require the analytic main argument to use the mass in the opening section.
for name, formulae in {
    "lead": (r"d_p=\frac{p-1}{p^2}=\frac1p-\frac1{p^2}",),


    "opening": (r"\frac{\logU}{D}=\sum_{p\inS}\frac{p-1}{p^2}\logp",),
    "mixture": (r"P(s)=\sum_pd_p\logp\,p^{1-s}",r"\frac{(p-1)\logp}{p^2}\,W(y_p)",r"C(\thetaM)^2=4b^{-88}"),
    "moments": (r"W_k(x)=P_k(\alphax_+)-P_k(\alpha(x+c)_+)",),
    "radius": (r"e^{\lambdau}\frac{1-e^{c\lambda}}{1-z}P(1-\lambda)",r"r_\alpha=1+1/(2\alpha)",r"r_a=l(1-e^{c\lambda_a})/(\alpha(1-a))",
               r"P(s)=D(s)-D(2s)",r"=(\sqrtq-1)e^{u/2}",
               r"\lim_{\alpha\to\infty}\alpha\logR_\alpha",r"1-\operatorname{Re}\rho:\rho\in{\calZ}"),
    "recovery": (r"B_k(0)-c=-(\sqrtq-1)r_\alpha^{-k-1}",
                 r"D=d_0d_2-d_1^2",r"P=\frac{d_0d_3-d_1d_2}{D}",
                 r"Q=\frac{d_1d_3-d_2^2}{D}")}.items():
    text = compact(name)
    for equation in formulae:
        assert equation in text, (name,equation)
assert r"\Lambda(" not in compact("moments")
assert r"\Lambda(" in compact("recovery")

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
    alpha = 256/delta**2
    kappa = F(J-1,2*J+100)
    assert delta*(2*J+100) == F(1,2)
    assert kappa == F(1,2)-F(51,2*J+100) <= alpha/(2*alpha+1)
    # The Chernoff exponent gain also covers the two limiting cutoffs.
    for y,v in [(0,delta/8),(1-delta/2,delta/8),(1+delta,-delta/8),(4,-delta/8)]:
        assert abs(y-1)>=delta*(y+1)/4
        assert (y-1)*v+y*v*v <= -delta**2*(y+1)/64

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
tail = r**201*24*ell*F(3,2)**200*(20*ell+F(1,8))/(8*N**8)
assert tail < F(3,10**10)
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
