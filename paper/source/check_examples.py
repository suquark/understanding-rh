"""Digit budgets, the common-price comparison and the optional list search."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from itertools import product
from math import ceil, comb, factorial as fact, isqrt
import re
from paper_test import pieces

for name, formulae in {
    "coefficients": (r"A_0(0)<0",r"F\leL-\delta",r"4G^2}{Nd^2}",
                     r"R_{\PP_p}(+)\preceqR_{\HH}(-)+\lambda(\logp)h(p-1)d_p"),
    "k8filter": (r"19-(5+1+6)=7", r"x_i=\sum_kL_{i,k}", r"Q^{n(D_0+2)}"),
    "ordered": (r"&K&r&\Gamma&r_i",r"2j<N&m&m&2&1",r"2j\geN&2m-1&4m-3&C_*^8&2Jt",
                r"\label{eq:row-translations}",r"\mathcalS(\varphi(T+U-A))=\mathcalD(\varphi(T+U+\Gammax))",
                r"\mathcalR(U)=\mathcalS(F(T+U-A))=\mathcalD(F(T+U+\Gammax))",
                r"c_i=\sum_{k=0}^{h-1}\binom{i+k}kw_{i+k}A^k",r"G=\mathcalS(F)-\sum_{i=m}^rc_id_i",
                ),
    "pair-examples": (r"F(T)=40T^3-30T^4+6T^5",r"F(T+2)=32+40T^3+30T^4+6T^5",
                r"G=40\cdot3-(120\cdot9-160\cdot24+60\cdot45+6\cdot27)=18",
                r"xy=0+1=1+0",r"18-32=21-35=1-15",r"e=21-1=20",r"z_{\rmpair}=64-2\cdot20=24",
                r"s_1=4",r"3=4-1",r"d_2=\mathcalS((T-3)^2)=0-6\cdot4+9=-15",r"G=-d_2=15",
                r"G-4=11=13-2=4-(-7)",r"xy=0+1=4-3",
                r"e=13-4=9",r"f=4-0=4",r"z_{\rmpair}=4\cdot4-9=7",
                   r"Y_r=180-220+60-6=14=32-18",
                   r"\mathcalR(U)=F(U-1)+3[T^3]F(T+U-1)",r"-180U^2+220U^3-60U^4+6U^5",r"21+14=35",r"1+14=15",
                   r"Y_2=1-2\cdot4=-7",r"16-4\equiv4\bmod8",r"B_2=4",
                   r"13-7=2+4=6",r"4-7=-7+4\equiv5",r"e_0=6-5=1",
                   r"\emph{Thecontributionat\(j=2\).}",r"\ref{ex:two-rows}",
                   r"Z_\Sigma=7-24=-17",r"U_2^-=7,\U_6^-=1014",r"U_2^+=0,\U_6^+=1010",
                   r"S=1021,\S'=1010",r"K_y=-129,\y=5"),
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
    "k8layout": (r"U_j^+=(z_j-U_j^-)\bmodM_\Sigma", r"P_0=2^{128}", r"a=1024P_0=2^{138}",
                 r"u_j=N-j+P_0+1", r"R_j=u_j^{40}", r"\rho_j=[A_N]_j=(\omega_j+o_j-d_j)\bmodq",
                 r"z_j-U_j^+-C_j=q^j\big(o_j-\floor{U_j^+/q^j}\big)",
                 r"n(c/2-1/R_j)\preceq\Delta_j"),
    "k8assembly": (r"A_N/q^m\equivq^aK_y+\floor{y/q^m}-\floor{C_\Sigma/q^m}\pmod{q^{N-m}}",
                   r"W(\{O,D_-,zD\})-W(\{O,D_-,xD\})\le(z-x)/2",
                   r"\eqref{eq:digitwidth}with\(z=1\)",
                   r"\HH(T)-\sum_j\HH(T_j)+\JJ(\mathcalP_N)-\JJ(T^+)",
                   r"\preceqnc\big(P_0+2+(N-w)/2+15a/32\big)",r"1/(u_j-1)-1/u_j",
                   r"\JJ(\mathcalP_N)=\sum_j(\Pi_j+\Delta_j)=\sum_j\HH(T_j)+\BB+\sum_j\Delta_j",
                   r"c\big(a/32-P_0-2\big)-\sum_{m\lej<N}1/R_j"),
    "k8increment": (r"\frac{\Delta_j}{n}", r"\gec/2-7/B^2"),
    "k8extraction": (r"2h_*b_\kappa(\xi_k)",r"C_q=nw+\sum_ir_i"),
    "certificate": (r"\kappa=1/(d\logb')",r"b_\kappa(\xi)=-\log(1-(b')^{-d\xi})",

               r"A=\max(A_0,A')",r"Y_U\leY_*+16n\log2",
               r"Y_U>Y_*+10n",r"16\log2<12",r"A\gedC_q",r"Y_*+13n",r"2/3<\log2<3/4"),
}.items():
    text = "".join(pieces[name].split())
    for formula in formulae:
        assert formula in text, (name,formula)

def remainder(old, requested, certificates):
    covered = max([old] + [min(level, old + tag) for tag, level in certificates])
    return covered, max(0, requested - covered)

assert remainder(2, 7, [(3, 6)]) == (5, 2)
# The old value, the profile height and the tag can each be decisive.
assert remainder(2, 7, [(3, 1)]) == (2, 5)
assert remainder(2, 7, [(3, 4)]) == (4, 3)
assert remainder(2, 7, [(3, 6), (6, 9)]) == (8, 0)
# With several alternatives compare with the best separate residual.
for base in range(6):
    for desired in range(10):
        for tag in range(6):
            for level in range(10):
                choices = [(tag, level), (3, 6)]
                alternatives = [max(0, desired - base)]
                for a, l in choices:
                    alternatives.append(max(0, desired - l, desired - base - a))
                loss = remainder(base, desired, choices)[1]
                assert loss == min(alternatives)
                passes = desired <= base or any(desired <= min(l, base+a) for a,l in choices)
                assert (loss == 0) == passes
print("Checked the profile decrease criterion in 3,600 cases.")

# Expand each of the two polynomials. Over the integers the late
# coefficients work at both bits. The early identity only needs parity.
for m in (2,4,8,16):
    for order in (0,m-1):
        start=m+order
        degree=m+3*order
        b=[comb(degree,n)*sum((-1)**(n-a)*comb(n,a) for a in range(start,n+1))
           for n in range(degree+1)]
        assert b[start] and not any(b[:start]) and sum(map(abs,b))<=3**degree
        if (m,order)==(2,1):
            assert b==[0,0,0,10,-15,6]
        for bit,i in product((0,1),range(degree+1)):
            shifted=sum(b[n]*comb(n,i)*bit**(n-i) for n in range(i,degree+1))
            if i==0:
                assert shifted==bit
            elif i<start:
                assert shifted%2==0
                if order==m-1:
                    assert shifted==0
            if order==m-1 and bit and i:
                assert shifted==(-1)**(i+1)*b[i]
            if order==0:
                assert shifted==comb(m,i)*bit**(m-i)

# The integer sum and the corresponding residue answer different queries.
# Among the four selected terms, term 2 (the first on the right) is missing.
bits=(1,0,1,1)
labels=(1,1,3,2)
terms=tuple(4*x+a for x,a in zip(bits,labels))
X=sum(terms)
assert terms==(5,1,7,6) and X==19
residue=X%4
assert residue==3 and (residue-1-1-2)%4==labels[2]
known=sum(terms[i] for i in (0,1,3))
assert X-known==terms[2]==7
assert 4*sum(bits)+residue-known==3!=terms[2]

# Example with m=2. The final row is zero on the first side, and u is
# selected only in the subsequent split of G-4, not in that row.
s=[1,4,0]
d=[sum(comb(n,k)*(-3)**(n-k)*s[k] for k in range(n+1)) for n in range(3)]
assert d==[1,1,-15]
assert [sum(comb(n,k)*3**(n-k)*d[k] for k in range(n+1)) for n in range(3)]==s
G,ub,ua=-d[2],13,4
vb,va=ub-G+4,ua-G+4
assert (G,ub,vb,ua,va)==(15,13,2,4,-7)
bb,ba=0,4
fb,fa=1-bb,1-ba
f=ba-bb
e=ub-ua
k,e0=divmod(e,8)
o=f-2*k
assert f==fb-fa and e==vb-va and o==2 and e0==1
assert 4*f-e==4*o-e0==7 and G-ub+va-4*(fa+bb)==7
assert divmod(ua-ub,8)==(-2,7) and f-2*(-2)==8 and 4*8-7==25
p1,q1,Y1=4*s[1],4*d[1],-4*s[0]
assert (p1,q1,Y1)==(16,4,-4) and (p1+Y1)%8==q1%8==4
Y2,B2=s[0]-2*s[1],q1
assert ub+Y2==vb+B2==6 and ua+Y2==va+B2==-3
assert ((ub+Y2)%8-(ua+Y2)%8)%8==e0
# The earlier bit fixes the shared correction in both terminal reads.
for s1 in range(9):
    d1=s1-3
    d2=-6*d1-9
    rhs=tuple(u+4+d2 for u in (ub,ua))
    correction=(4*s1-4)%8
    assert correction==4*((s1-1)%2)==(4*d1)%8
    left=tuple((u+1-2*s1)%8 for u in (ub,ua))
    assert left==tuple((v+correction)%8 for v in rhs)
    assert (left[0]-left[1])%8==e0
    if s1==5:
        assert (d1,d2,rhs,correction,left)==(2,-21,(-4,-13),0,(4,3))
    if s1==4:
        assert (d1,d2,rhs,correction,left)==(1,-15,(2,-7),4,(6,5))

# Parse every printed row of the K=3 example, in order of degree.
def translate(rows, displacement):
    return [sum(comb(n,k)*displacement**(n-k)*rows[k] for k in range(n+1))
            for n in range(len(rows))]

sample=pieces['pair-examples'].split(r'\label{ex:two-rows}')[1].split(r'\end{example}')[0]
array=sample.split(r'\begin{array}',1)[1].split(r'\end{array}',1)[0]
printed=[(name,[int(c) for c in row[1:].split('&')])
         for name,row in re.findall(r'(?m)^\s*([^&\n]+)((?:&-?\d+){6})',array)]
assert [name for name,_ in printed]==['n','s_n','d_n',r'w_n','c_n']
assert printed[0][1]==list(range(6))
s=[1,0,0,3,0,0]
assert printed[1][1]==s
b=[0,0,0,40,-30,6]
# Gamma=2, A=1. Compare both bits against the omitted terms,
# which depend only on A and first pieces.
for x in (0,1):
    L=2*x+1
    d=translate(s,-L)
    assert translate(d,L)==s and translate(d,2*x)==translate(s,-1)
    values=[z+n*d[n-1] if n else z for n,z in enumerate(d)]
    shifted=translate(values,2*x)
    phi=[z+(i+1)*b[i+1] if i<5 else z for i,z in enumerate(b)]
    coeff=[sum(phi[n]*comb(n,i)*(2*x)**(n-i) for n in range(i,6)) for i in range(6)]
    if x:
        fx=[sum(b[n]*comb(n,i)*(2*x)**(n-i) for n in range(i,6)) for i in range(6)]
        assert [row for _,row in printed[2:]]==[d,fx,coeff]
        t=[sum(fx[n]*comb(n,k)*d[n-k] for n in range(k,6)) for k in range(6)]
        assert t==[584,-450,-180,220,-60,6] and -sum(t[2:])==14
    back=[sum(phi[n]*comb(n,i)*(-1)**(n-i) for n in range(i,6))-b[i] for i in range(6)]
    assert (back[0],back[3])==(194,-60) and coeff[:2]==[32*x,0]
    assert d[3]+3*L*d[2]+3*L**2*d[1]+L**3*d[0]==s[3]
    earlier=translate(s,-1)
    terms=[-comb(5,k)*earlier[5-k] for k in range(2,6)]
    assert terms==[-20,-10,5,-1]
    tail=[-sum(comb(n,k)*earlier[n-k] for k in range(2,n+1)) for n in range(6)]
    assert tail==[z-a for z,a in zip(shifted,s)]==[0,0,-1,2,-3,-26]
    fx=[sum(b[n]*comb(n,i)*(2*x)**(n-i) for n in range(i,6)) for i in range(6)]
    assert fx==[32*x,0,0,40,-30+60*x,6]
    total=sum(c*z for c,z in zip(b,values))
    if x:
        assert (total,60*values[4])==(3162,-3060)
    G=120-total-x*60*values[4]
    Y=[b[n]*tail[n] for n in range(3,6)]
    assert Y==[80,90,-156] and 32*x-G==sum(Y)==14
    assert G==120-sum(coeff[i]*d[i] for i in range(2,6))
    assert sum(z*v for z,v in zip(back,s))==sum(Y)
    ub,ua=21,1
    vb,va=32*x-G+ub,32*x-G+ua
    assert (vb,va)==(35,15) and G-ub+vb==32*x==G-ua+va
    assert (ub+sum(Y))%64==vb and (ua+sum(Y))%64==va
assert G==18 and ub-ua==vb-va==20 and divmod(20,64)==(0,20)
assert 2*(G-ub+va)==64-2*20==24
Z=7-24
E2,E6=-(9%8),-2*((-20)%64)
assert (E2,E6)==(-1,-88)
assert (7-E2)//4==o and (-24-E6)//64==1
assert (Z,4*o+64,E2+E6)==(-17,72,-89)
M=1024
seen=set()
for u6 in range(M):
    u2,v2=7,0
    v6=(-24-u6)%M
    S,V=(u2+u6)%M,(v2+v6)%M
    K,y=divmod(Z-V,8)
    assert K==S//8+128*((Z-V)//M)
    assert y==S%8 and S==(8*K+y)%M
    seen.add((S,V))
    # The intervening positions contribute zero. Check the update at
    # every j including carries through these zero terms.
    total=P=corrected=C=word=0
    for j in range(2,10):
        h=2**j
        uj,vj,oj,Ej={2:(u2,v2,o,E2),6:(u6,v6,1,E6)}.get(j,(0,0,0,0))
        assert P==total%h and (uj+vj-h*oj-Ej)%M==0
        # Compare with the residue of the original sum as a control.
        original_bit=(oj+total//h-vj//h)%2
        total+=uj
        P=(P+h*original_bit+Ej-vj%h)%(2*h)
        assert total%(2*h)==P
        Cj=Ej-vj%h
        rho=(oj+corrected//h-vj//h)%2
        inc=h*(oj-vj//h)
        assert inc==Ej+h*oj-vj-Cj
        corrected+=inc
        C+=Cj
        word+=h*rho
        assert word==corrected%(2*h) and (word+C)%(2*h)==P
    assert P==S and corrected%4==0 and C%4==y%4
    assert word//4==(2*K+y//4-C//4)%(M//4)
    if u6==1014:
        assert (v6,S,V,K,y)==(1010,1021,1010,-129,5)
assert sorted(seen)==[(u,(Z-u)%M) for u in range(M)]
print("Both signed row examples, sum -17 and all 1,024 choices of the second split checked.")

# Use 1/2 < log 2 < 1 by integrating 1/t on (1,2).
q = 2
for x in (0,1):
    pairs = [(u,(x-u)%2) for u in (0,1)]
    assert all((a+b)%2==x for a,b in pairs)
    assert sorted(b for a,b in pairs)==[0,1]
    assert len(set(pairs))==2
for B, c in product((16, 2**100, 6**40, 17**40), (F(1,2), F(1))):
    T = B**120
    eta, gamma, sigma = F(1, B**2), F(1, B**60), F(1, B**45)
    star = gamma*(1+sigma)
    lam = gamma*sigma/(1-gamma)
    assert 0 < gamma < star < 1 and 0 < lam < 1
    assert (1-lam)*gamma + lam == star
    # Bound the angular loss by squaring the lower bound for T/sqrt(1+T²).
    assert (1-F(1, T))**2*(1+T*T) <= T*T
    assert 0 < F(1, 2)-gamma-F(1, T) < F(1, 2)
    # Pair the two ordinates, then pay the exceptional strip once.
    missing = gamma + F(1,2*T)
    edge = 3*gamma*c*missing
    split = 4*c/T
    assert edge <= 4*gamma**2 and edge + split <= 8*gamma**2
    # The integral on J_* is at least (1-6 eta) * (c-6 eta).
    assert (1-6*eta)*(c-6*eta) >= c-12*eta
    net = (gamma*sigma*(c/2-6*eta)-edge-split)/lam
    floor = (1-gamma)*(c/2-6*eta)-8*gamma/sigma
    assert net >= floor >= c/2-7*eta >= c/2-F(1,B)
    # The additional strips in the separate comparison.
    assert 20*gamma**2+split <= F(25,T)

    assert 8*B**(742+200)<=B**5000
    total = F(5,B**200)
    assert total < c/T
    # The split loss is already charged to the comparison at the vertical site.
    assert c*(1-F(3,2*T))-total-c/(2*T)>=c*(1-F(3,T))
    assert lam*star/2<=F(1,T)
    assert c*(1-F(3,T))-c*lam*star/2>=c-split
    assert 8*gamma/sigma+3*gamma <= eta


# Check the semicircle bound independently by the two exact triangle widths.
# The two radicals are enclosed separately.
def root(N,y):
    scale=64*(N+1)**3*y.denominator**4
    square=(N*N+y*y)*scale**2
    assert square.denominator==1
    lo=isqrt(square.numerator)
    return F(lo,scale),F(lo+(lo*lo<square),scale)

for N in (2,32,100,2**100):
    xx=(F(0),F(1,16),F(1,4),F(1))
    for i,y in enumerate(xx):
        a,b=root(N,1-y)
        # The two copy costs add D to the hull of O, D_- and yD.
        if y in (F(0), F(1,16)):
            bound = F(1,2) if y == 0 else F(15,32)
            assert 0 < (1-y+N-b)/2 <= (1-y+N-a)/2 <= bound
        for x in xx[:i]:
            A,B=root(N,1-x)
            assert 0 < (y-x+a-B)/2 <= (y-x+b-A)/2 <= (y-x)/2
    assert root(N,F(1))[1]-N<=F(1,2*N)

for m,b,P,a in [(7,2,3,2),(8,2,7,1),(11,3,11,3)]:
    N,w=m*b*b,m+a
    assert 2*w<N and N-m+P+1<=m**2
    sizes=[N-j+P+1 for j in range(m,N)]
    gaps=[F(1,u-1)-F(1,u) for u in sizes]
    rates=[F(1,u**40) for u in sizes]
    assert all(x<=y for x,y in zip(rates,gaps))
    assert sum(rates)<=sum(gaps)==F(1,P+1)-F(1,sizes[0])<1
    for c in (F(1,2),F(1)):
        R=sizes[0]**40
        assert N<2*sizes[0] and N<R and R**6000>=N*R**5000
        quotient=((N-w)*F(1,2)+P+2)*c
        lower=sum(c/2-x for x in rates)
        extra=a*c*F(15,32)
        assert lower-quotient-extra==c*(F(a,32)-P-2)-sum(rates)

assert 20_000_000-128>=12
assert 2**12>1024 and 1024*2**128==2**138
assert (31*2**128-2)*F(2,3)-1>20*2**128+16
assert all(F(4*m**3,m**10)<1 for m in (2,16,1024))
assert 2**128-4>16
for P in (8,9,16,27,64):
    assert F(P+1,4)<=F(P-2,2)
    assert 2*(2**(P-2))<2**P
print('Verified the one-bit increments, both copy costs and the final surplus.')

# For a fixed height h and signal degree k, the loss from the number
# of terms uses the row degree e only after subtracting the prime gain.
for E in range(10):
    for k in range(12):
        D=E+k
        for b in (F(0),F(1,128),F(1,2),F(1)):
            for total in (F(0),F(5),F(99,4)):
                charge=total*k+b*D-(total+2-1)*k
                assert charge==(b-1)*k+b*E<=b*E
                base=F(5,16)*D-F(3,8)*E
                step=F(1,256)
                changed=F(5,16)*D-(F(3,8)-step*b)*E
                assert changed-base==step*b*E

# The rational enclosure used in the reference subtraction. Compare the
# printed bound with a second bracket from (1-x/N)^N <= exp(-x).
def log_bounds(r, tolerance):
    assert r > 0 and tolerance > 0
    t = (r-1)/(r+1)
    term, value, k = t, 0, 1
    while True:
        error = 2*abs(term)/(k*(1-t*t))
        if error <= tolerance:
            return value-error, value+error
        value += 2*term/k
        term *= t*t
        k += 2

for x, eps in product((F(1,3), F(1,2), F(1), F(2)), (F(1,4), F(1,8), F(1,16))):
    N = ceil(x/eps)
    u = x/N
    assert 0 < u <= eps and N*u/(1+u) >= x/(1+eps)
    dlo, dhi = (1-u)**N, (1+u)**(-N)
    # The two bounds are positive. Test the actual approximation on
    # a finer inner bracket to avoid charging the same error twice.
    assert 0 < dlo < dhi < 1
    approx = log_bounds(1/(1-dhi), eps/128)
    inner = (1-u/4)**(4*N)
    assert dlo < inner < dhi
    exact_lo = log_bounds(1/(1-inner), eps/128)[0]
    assert approx[1] - exact_lo < eps
    assert log_bounds(1-dhi, eps/128) == (-approx[1], -approx[0])

# Use logarithms of rationals for both the reference and the score.
log2lo,log2hi=log_bounds(F(2),F(1,10**10))
assert F(2,3)<log2lo<log2hi<F(3,4)
def wire_base(a,E):
    B=F(a+1,a)
    return 1/(1-B**(-E))
assert wire_base(2,3)==F(27,19)
for a,d,r in product((1,2,7,23),(1,3,4,15),(1,2,3,7)):
    u=F(r,d)
    unit=F(a+1,a)
    q0=wire_base(a,r)
    assert q0==F((a+1)**r,(a+1)**r-a**r)>1
    assert (1-1/q0)**d==unit**(-d*r)
    for B in (F(1,2),F(3,4),F(3)):
        for k in range(4):
            # Clear the denominator of B. The remaining weight exponent is integral.
            m=B.denominator
            score=-d*u*B*2**k
            assert (score*m).denominator==1 and (score*m).numerator==-B.numerator*r*2**k
            assert wire_base(a,2**k*r)==1/(1-(1-1/q0)**(2**k))
for n,base in product((1,2,9),(F(0),F(19,5),F(10**8))):
    lower=base+16*n-1-F(n,4)
    upper=base+3*n+F(1,2)+F(n,4)
    assert lower>base+13*n and upper<base+4*n
    assert lower-n>base+16*n*log2hi>base+16*n*log2lo>base+10*n>upper
    for chosen in range(3):
        rates=[upper]*3
        rates[chosen]=lower-n
        assert [i for i,y in enumerate(rates) if y>base+16*n*log2hi]==[chosen]
print('Common rational logarithms and the finite list of coefficient rates checked.')

def picture(file, label):
    return pieces[file].split(r'\art{fig:'+label+'}',1)[1].split(r'\stoppic',1)[0]

def series(pic, names):
    raw = re.findall(r'\\foreach\s+'+re.escape(names)+r'\s+in\s*\{([^\n]+?)\}\s*\{',pic)
    assert raw
    return raw

# fig:fork. Undo the unequal axis units. The right plot uses 45 and 84.
fork=picture('k8filter','fork')
points=re.findall(r'\\draw\[[^]]*->\]\(0,0\)--\((\d+),(-?\d+)\);',fork)
arrows=[(F(x)/72,F(y)/26) for x,y in points[:3]]
assert arrows==[(1,-1),(1,3),(2,2)]
assert tuple(a+b for a,b in zip(*arrows[:2]))==arrows[2]
for x,y,want in ((75,49,F(7,12)),(90,42,F(1,2)),(105,35,F(5,12))):
    r=F(x,45)-1
    assert (3-r)/4==want==F(y,84)
    assert f'({x},{y})' in fork
assert (F(75,45)-1,F(105,45)-1)==(F(2,3),F(4,3))

# fig:windows. Recover the tent graphs in units of chi and eta*chi^2.
windows=picture('k8increment','windows')
for style,half,knots in [
        ('accent,line width=1.4pt',F(3,2),[-2,F(-3,2),0,F(3,2),2]),
        ('ink,dashed,line width=1pt',F(1,2),[F(-1,2),0,F(1,2)])]:
    curve=windows.split(r'\draw['+style+']',1)[1].split(';')[0]
    points=[(F(x,48)-2,F(y,48)) for x,y in (map(int,t) for t in re.findall(
        r'\((\d+),(\d+)\)',curve))]
    assert points==[(x,max(0,half-abs(x))) for x in knots]
assert r'\fill[pale](72,0)rectangle(120,81)' in windows
chi,t=F(1,8),F(25,16)
for h,ends,gain in [(chi/2,(F(3,2),F(13,8)),0),(3*chi/2,(F(11,8),F(7,4)),F(1,32))]:
    assert (t-h,t+h)==ends
    assert sum(chi*max(0,h-abs(t-1-i*chi)) for i in range(1,8))==gain
assert F(3,2)/(2*t)==F(12,25)==F(1,2)-F(1,50)

print('Plotted slopes, three intervals and the horizontal fraction verified.')

# Read both rows of the table of ordered pairs. Reconstruct the common
# packets in the text and verify both fan sums as well as the integer signs.
fan=pieces['k8filter'].split(r'\label{ex:two-lanes}',1)[1].split(r'\end{example}',1)[0]
assert r'u=(1,0)' in fan and r'v=\pi^{-1}u=(0,1)' in fan
assert r"\((a',u)\)" in fan
assert r'\((Y,v)\)' in fan and r"a'=\pi Y-u" in fan
packet_rows=[s for s in fan.splitlines() if s.strip().startswith('(') and '&' in s]
assert len(packet_rows)==2
def binary_sum(a,b):
    return tuple((x+y)%2 for x,y in zip(a,b))
def times(a,b):
    return tuple(x*y for x,y in zip(a,b))
for words,sign in zip(packet_rows,(-1,1)):
    y,l,pyv,au,diff=[(int(x),int(y0)) for x,y0 in re.findall(r'\((-?\d+),(-?\d+)\)',words)]
    u,v=(1,0),(0,1)
    r,ll,rr=u,y,v
    assert y==((1,0) if sign<0 else (0,1))
    assert binary_sum(l,r)==y[::-1] and u==r and v==u[::-1]
    assert binary_sum(ll,rr)==binary_sum(y,v)
    assert times(y,v)[::-1]==pyv and times(l,u)==au
    assert binary_sum(pyv,au)==times(u,u)
    positive=times(ll,rr)[::-1]
    assert tuple(x-t for x,t in zip(positive,au))==diff==(sign,0)
print('Both signed two-lane products agree with the printed ordered pairs.')

# Keep the totals (3,1) fixed. The two terms use the same allowed sector.
def translated(z,u,e):
    return comb(u,e)*comb(z,2)**(u-e) if u>=e else 0
slices=[]
for y in (5,7):
    M=[[translated(5,u,e)*translated(y,3-u,1-e) for u in range(4)] for e in (1,0)]
    if y==7:
        for tab in (M,[[a%2 for a in row] for row in M]):
            assert r'\begin{pmatrix}'+r'\\'.join('&'.join(map(str,row)) for row in tab)+r'\end{pmatrix}' in pieces['k8extraction']
    else:
        assert M==[[0,100,200,300],[300,200,100,0]]
    slices.append(M)
assert not any(z%2 for row in slices[0] for z in row)
assert slices[1][0][1]==441
for z in (0,1):
    a,b=5+2*z,7-2*z
    for e,u in product(range(2),range(4)):
        assert translated(a,u,e)*translated(b,3-u,1-e)%2==(u==2*z+e)
assert 'n_1=2z+e' in pieces['k8sectors']

# In the quotient example, the second signed division rounds down.
qtotal=7-24-1010
assert divmod(qtotal,1024)==(-2,1021)
assert 1021//8+128*(qtotal//1024)==qtotal//8==-129
assert r'128\floor{-1027/1024}=-256' in pieces['pair-examples']
# At a=N=2 the last two columns have the same endpoint in both arrays.
# Use exact vectors of norm five with both signs for the cross term.
assert r'8(sR_1+\sigma)-4R_1' in pieces['local-depth']
for w2 in ((4,3),(-4,-3),(4,-3)):
    w1=(3,4)
    start=[(-3,-4),(-3,-4),tuple(-z for z in w2),(0,0)]
    end=[w1,w1,start[2],(0,0)]
    savings=[F(sum(x*(b-a) for x,a,b in zip(w1,start[i],end[i])),5) for i in range(4)]
    assert savings==[10,10,0,0]
print("Signed products, sector slices, quotient and connecting bits passed.")
