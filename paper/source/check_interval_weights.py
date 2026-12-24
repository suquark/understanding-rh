"""Endpoint, interpolation and digit extraction tests in Sections 13 and 14."""
from pathlib import Path
from math import comb, prod, isqrt, floor, ceil
from fractions import Fraction as Q
from itertools import product, combinations
from collections import defaultdict
from decimal import Decimal as D, getcontext
if not __debug__:
    raise SystemExit('Assertions are required')
getcontext().prec=72
here=Path(__file__).resolve().parent
src=here
def compact(file,*keys):
    data=''.join(file.read_text().split())
    for key in keys:
        assert ''.join(key.split()) in data,(file.name,key)
compact(src/'walk.tex','(F_j-G_j-|d|\\rho_j)_+',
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
     r'r_p(A)\ler_*+\lambdaC_p+\epsilon/2', r'r_{-\alpha}(A)\ler_*+\epsilon/2+\frac{\alpha}{\kappa}\Big(C+\sum_pC_p\Big)')
compact(src/'k8sensors.tex',r'C_{\rm before}\preceq C_{\rm after}+\tfrac18',
        r'C_{\rm aux}=\sum_i\sum_{[l,R]\in\mathcal I_i}2h_* b_\kappa(R)')
compact(src/'k8extraction.tex',r'(h_*klu+h_*Re)/\kappa',r'b_0(u+e)/\kappa',
        r"(X_i^{u_i}+X_{j(i)}^{v_i})^{q_i}(X_i+X_i^2)^{r'_i}",r'\sum_i c_i n_i+(s+1)B',r'z^b\prod_iY_i^{n_i}',r'\bar P_\kappa\preceq P_\kappa')

compact(src/'search.tex',r'Y_*+16n-1-3n/4>Y_*+13n',r'Y_*+3n+1/4+n/4<Y_*+4n')
compact(src/'certificate.tex',r'16n\log2',r'Y_U>Y_*+10n')
# The same column works for both possible values of a bit. Work with
# sets of exponent vectors, cancelling pairs over the binary field.
def check_paired_powers():
    def pair(i,a,b):
        if 2*a[i] <= b[i]:
            return i,1,2
        for j,x in enumerate(a):
            u,v=1,1
            while v*x > u*b[i]:
                u*=2
            while 2*v*x <= u*b[i]:
                v*=2
            if u*b[i] < v*b[j]:
                return j,u,v
        raise AssertionError((a,b,i))
    def polynomial_product(P,U,V):
        out=set()
        for x in P:
            for y in (U,V):
                out.symmetric_difference_update({tuple(h+k for h,k in zip(x,y))})
        return out
    def check(a,b,n):
        s=len(n)
        def mon(i,k):
            return tuple(k if j==i else 0 for j in range(s))
        def wt(f,x):
            return sum(g*h for g,h in zip(f,x))
        c=[min(y,2*x) for x,y in zip(a,b)]
        B=max(b)
        assert all(0<x<y for x,y in zip(a,b))
        P={mon(0,0)}
        for i,N in enumerate(n):
            j,u,v=pair(i,a,b)
            assert min(u,v)==1 and max(u,v).bit_count()==1
            assert u*a[i]<=B and v*a[j]<=u*c[i] and u*b[i]<v*b[j]
            seen.add((u>1)-(v>1))
            q,r=divmod(N,u)
            for _ in range(q):
                P=polynomial_product(P,mon(i,u),mon(j,v))
            for _ in range(r):
                P=polynomial_product(P,mon(i,1),mon(i,2))
        for label in (0,1):
            poly={(x[0]+label,)+x[1:] for x in P}
            assert max(wt(a,x) for x in poly)<=wt(c,n)+(s+1)*B
            # Expand the actual input column after X_i = z + Y_i.
            # For z=1 the exponents are precisely the binary submasks.
            for z in (0,1):
                terms=set()
                for x in poly:
                    if z==0:
                        terms.symmetric_difference_update({x})
                    else:
                        masks=[[v for v in range(t+1) if v&t==v] for t in x]
                        terms.symmetric_difference_update(product(*masks))
                low={m for m in terms if wt(b,m)<=wt(b,n)}
                assert low==({n} if z or not label else set()),(a,b,n,label,z,low)
    seen=set()
    count=0
    assert pair(0,(2,6),(3,8))==(1,2,1)
    check((2,6),(3,8),(3,0))
    for shifts in product((-1,0,1), repeat=3):
        t=[Q(2)**d for d in shifts]
        a=[t[i]*(3+i) for i in range(3)]
        b=[t[i]*(4+i) for i in range(3)]
        for n in product(range(5), repeat=3):
            check(a,b,n)
            count+=1
    for r in range(1,8):
        for j in range(r):
            for k in range(17):
                check([2**j],[2**r],(k,))
                count+=1
    assert seen=={-1,0,1}  # a translate to the right, no shift, or to the left
    print('Columns before and after substitution, both bit values and both labels:',4*(count+1))
check_paired_powers()

# Test the prime average and both coefficient degrees including a=0.
w=((Q(1,3),Q(2,3),0),(0,1,0),(Q(3,7),0,Q(4,7)))
count=0
for kappa,u,rho,d in product((Q(3,2),Q(35)),(Q(1,321),Q(2,519)),(Q(1),Q(2,7)),(Q(1,8),Q(13))):
    M=len(w)
    alpha=u/M
    scale=u/kappa
    base=Q(11,5)
    for a in product(range(3),repeat=3):
        n=sum(a)
        for e in range(n+1):
            k=n-e
            score=-(sum(a[i]*(i+2) for i in range(3))+e*5)/kappa
            for mass in (base+rho+16,Q(0)):
                cj=base+rho-mass
                local=[score+u*mass*(sum(a[i]*w[i][p] for i in range(3))-e*w[-1][p])/kappa for p in range(M)]
                assert sum(local)-M*score==u*mass*k/kappa
                damped=score-alpha*(cj*k+rho*e)/kappa
                assert (sum(local)-M*damped)/scale==base*k+rho*n
                if mass:
                    raised=score+16*alpha*k/kappa
                    assert raised-damped==alpha*rho*e/kappa
                    lowered=score-d*k/kappa
                    assert (d+16*alpha)*score==d*raised+16*alpha*lowered
                count+=1
print('Individual prime scores, damping and two-sided interpolation:',count)

# Absolute values of every entry for a two-power sensor.
# exp(h)=2, exp(-R)=1/2. The remaining exponential weight depends
# only on the power total. Its geometric ratio is less than one.
single=defaultdict(int)
for i,j in product(range(3),repeat=2):
    n=i+j
    for z in (-2,0,2):
        row=[comb(n,e)*abs(z)**(n-e) for e in range(n+1)]
        val=sum(Q(a,4**(n-e)) for e,a in enumerate(row))
        assert val<=Q(3,2)**n
        for e,a in enumerate(row):single[i,j,e]+=a
assert D('1.5')*(-D('0.5')).exp()<1
def add(i,j):return tuple(a+b for a,b in zip(i,j))
totals={(0,0,0):1}
for N in (1,2,3):
    nxt=defaultdict(int)
    for a,c in totals.items():
        for b,h in single.items():nxt[add(a,b)]+=c*h
    totals=nxt
    def weight(k):
        i,j,e=k
        return Q(1,4**(i+j-e))
    assert sum(c*weight(k) for k,c in totals.items())==sum(c*weight(k) for k,c in single.items())**N
    print('Absolute coefficient products grouped by sector:',N,len(totals))

# A moved non-last line must not move the row. The reference then stays fixed.
x=Q(7)
f=x-3
g=9-x
raised=max(f,f+(5-x)/8+Q(1,64))
assert max(0,raised-g)==max(0,f-g)
assert max(0,raised-g-Q(1,64))!=max(0,f-g)
assert (Q(5)-Q(41,8))/8+Q(1,64)==0
for x in (Q(21,4), Q(23,4), Q(6), Q(51,8)):
    dv=max(0,2*x-Q(23,2))-max(0,2*x-12)
    assert dv==(0 if x<6 else Q(1,2))
print('Piece crossing, row-shift negative control and reference shoulders: OK')

# Enumerate exact open prime intervals and use formal independent log p symbols
# to check the partial-summation identity, including i=j and prime endpoints.
def prime(p):return p>1 and all(p%d for d in range(2,isqrt(p)+1))
prefix=empty=integer_both=0
passed=set()
for L,R in ((2,5),(3,9),(5,11),(8,15),(13,19)):
    D0=R**2
    primes=[p for p in range(2,R+1) if prime(p)]
    def entry(p):return p**(D0*(p-1)//(p*p))
    V={j:prod(entry(p) for p in primes if L<p<=j) for j in range(L,R)}
    state=Q(0)
    for j in range(L,R):
        state=max(state,Q(V[j],j**D0))
        for M in (1,2,4,7,16):
            good=state*pow(M*(j+1),D0)<=V[j]*pow(M+1,D0)
            exhaustive=all(V[i]*pow(M*(j+1),D0)<=V[j]*pow(i*(M+1),D0) for i in range(L,j+1))
            assert good==exhaustive
            passed.add(good)
        for i in range(L,j+1):
            for p in primes:
                right=Q(p<=j,j)-Q(p<=i,i)+sum(Q(k>=p,k*(k+1)) for k in range(i,j))
                assert right==Q(i<p<=j,p)
    for y,z in combinations([Q(n,7) for n in range(7*L,7*R+1)],2):
        i,j=floor(y),ceil(z)-1
        assert L<=i<=j<R and Q(j+1,i)>=z/y
        assert V[j]==V[i]*prod(entry(p) for p in primes if y<p<z)
        assert [p for p in primes if y<p<z]==[p for p in primes if i<p<=j]
        empty+=i==j
        integer_both+=y in primes and z in primes
        prefix+=1
assert passed=={True,False}
print('Prefix tests and open intervals:',prefix,'single step:',empty,'two prime endpoints:',integer_both)

trials=0
for m,A,ratio in product((16,128), (Q(1,64),Q(7,3),Q(2)), (None,Q(3,2),Q(2))):
    B=A*(ratio or 1+Q(1,m**5))
    S,r=(A+B)/2,(B-A)/8
    trim=1+Q(1,m**32)
    assert B-A>=B/(2*m**5) and (B-A)/4>B/m**32
    assert S/2<S-r and trim*A<S-2*r<S+2*r<B/trim
    W=lambda x:x/2-S/r*abs(x-S)
    assert W(S-r)<0<W(S) and W(S+r)<0
    for v in (-1,0,1):
        x=S+v*r/16
        assert W(x)>=x/2-S/16>3*x/8
        assert S-r/12<=x/(1+Q(1,m**8))<=x*(1+Q(1,m**8))<=S+r/12
        speed=m**110
        assert 2*B/speed<r/48
        for edge in (x*(1-Q(2,speed)),x*(1+Q(2,speed))):
            assert abs(edge-S)<r/12 and edge>2*S/3 and W(edge)>3*edge/8
    assert (r/8)/B==(B-A)/(64*B)>=(B-A)/(128*A)
    trials+=1
print('Gap boundaries, both certificates and the larger Lean interval:',trials)

# Extra uniform-step mesh for comparison with the doubling grid in check_windows.
# speed is M' in the rising and falling lines, separate from the scan parameter M.
edges=0
for speed,w0,sigma in [(4,1,Q(1)),(8,1,Q(1,32)),(16**110,9,Q(1,2**47)),
                       (256**110,32,Q(1,2**1300))]:
    omega=sigma/2**(w0+6)
    K=ceil(4*speed*(sigma-omega)/omega)
    dx=(sigma-omega)/K
    assert K==4*speed*(2**(w0+6)-1) and dx==omega/(4*speed)
    assert Q(2,2**w0)*sigma==128*omega
    def line(i,x):
        return x/4-omega+(i*(x-omega)-dx*i*(i+1)/2)/(16*K)
    top=line(K-1,sigma)
    assert line(0,omega)<0<top<5*sigma/16
    assert top-speed*(sigma*(1+Q(1,speed))-sigma)<0
    assert top+speed*sigma/2-line(K-1,sigma/2)>speed*sigma/2
    indices=range(K) if K<=4096 else [0,1,K//2,K-2,K-1]
    for i in indices:
        z=omega+i*dx
        left,right=z*(1-Q(2,speed)),z*(1+Q(2,speed))
        assert omega/2<=left<z<z+dx<right<=2*sigma
        if i:assert line(i,z)==line(i-1,z)
        if i<K-1:assert line(i,z+dx)==line(i+1,z+dx)
        else:
            assert z+dx==sigma and line(i,sigma)>line(i-1,sigma)
            assert sigma*(1+Q(1,speed))<right
        for x in (z,z+dx):
            assert x/4-omega<=line(i,x)<=5*x/16-omega
        edges+=1
print('Equal grid intervals and the last falling side:',edges)

# Check huge powers by exponents without constructing them.
for J,t in ((100000,272),(2**17,272),(100000,2**151),(10**9,2**151+1)):
    assert t>=200 and J<=2**(t//16) if t<=1000 else J.bit_length()<=t//16
    lo=J*t
    assert lo>=20000000
    assert 215*t<=lo and 4*lo+208*t<=5*lo
    assert 1+4*lo+201*t<20*lo
    assert 20*lo-1-(2*J+101)*t>(2*J+100)*t
    assert 3*lo+10*lo<20*lo
    assert 101*t<=lo and 2*lo+100*t<=3*lo and 2*t<=lo
    assert 5+lo+3*t<=3*lo and 2*lo+3*lo<=5*lo and 1+10*lo<=60*lo
    assert 1+t<10*lo and 5+4*lo+206*t<110*lo
    assert Q(5,32)+Q(1,16)<1
print('Exponent bounds, including 2t=C0: OK')

# Check both finite endpoints against the dyadic inequalities actually used.
compact(src/'k8sensors.tex',r'd=\Delta/16',r'd=P/16',
        r'\frac{48}{b^{93}}+\frac{b^2}{4m^3}+\frac{e^{-15}}{16}<\frac12',
        r'\sum_\pm d_\pm b_\kappa(t_\pm)-2h b_\kappa(R)',r'G_j(s)-F_j(s)\ge F_j(s_j)/2')
for b in (2,8,32,2**31):
    for m in (b,b**2,b**9):
        X=m*m*b**100;P=Q(b,X);ss=Q(1,32*m*b**3)
        sig=P/8
        assert P<ss and P/Q(m**8)<=Q(1,b*X)
        assert Q(5)*b*P/16 < (m**10-32*m)*ss/2
        # u,e are upper bounds on exp(-3b), exp(-15). Only the scalar
        # implications are tested on these small parameters.
        u=Q(1,m**32);e=Q(1)
        C=(5*m*b**3+m**5*u)/ss+Q(b*X,m**3)
        combined=2*P/16*C+2*(sig/32)*(C+e/sig)
        assert combined<=P/4*C+e/16<=Q(48,b**93)+Q(b*b,4*m**3)+e/16<Q(1,2)
# Compare the older interval construction with its limiting charge.
for m in (2**4,2**15,2**128):
    h=m**10
    V=h+32*m
    for cost in (Q(1,3), Q(1,2**20)):
        for count in (1,2,17):
            K=V+1+ceil(2*count*V*V/cost)
            for u,v in ((Q(1,7),Q(1,6)),(Q(3,2),Q(3)),(Q(2),Q(4))):
                L=K*u/(K+V)
                R=K*v/(K-V)
                assert 0<L<u<v<R
                def cap(s):
                    r=V*s
                    from_strip=r-Q(K,V)*max(V*u-r,r-V*v,0)
                    assert from_strip==min(V*s,V*s+K*(s-u),V*s+K*(v-s))
                    return from_strip
                assert cap(0)==-K*u<0 and cap(L)==cap(R)==0
                for s in (L/2,L,(L+u)/2,u,(u+v)/2,v,(v+R)/2,R,R*2):
                    assert (cap(s)>0)==(L<s<R)
                    assert (cap(s)==V*s)==(u<=s<=v)
                # log x <= x-1 on each side, or on the product of the ratios.
                assert V*count*(u/L*R/v-1)==Q(2*count*V*V,K-V)<cost
print('Plateau, exterior zeros and a common finite error allowance verified.')

for n in (1,2,17,2**48):
    assert 16*n-1-Q(3*n,4)>13*n>16*n*Q(3,4)
    assert 16*n*Q(2,3)>10*n
    assert 3*n+Q(1,4)+Q(n,4)<4*n
assert 1/(1-Q(3,2)**(-3))==Q(27,19)
print('Rational cost and search margins: OK')


# Check the product comparison and the active pieces after small score changes.
from fractions import Fraction as Q
from itertools import product
from math import comb, prod, isqrt, ceil
from collections import Counter
from pathlib import Path

counts = Counter()


def row_polynomial():
    # X = exp(-(Gamma+c)), R = exp(-rho) are represented by rational numbers.
    for signal in range(-3, 4):
        for X, R in [(Q(1, 16), Q(3, 4)), (Q(1, 12), Q(1, 2))]:
            ratio = abs(signal)*X+R
            assert 0 < ratio < 1
            geom = Q(0)
            for powers in product(range(6), repeat=3):
                a = sum(powers)
                terms = [comb(a, e)*abs(signal)**(a-e)*X**(a-e)*R**e
                         for e in range(a+1)]
                assert sum(terms) == ratio**a
                geom += sum(terms)
                counts['coefficient sums'] += 1
            assert geom == ((1-ratio**6)/(1-ratio))**3
    # Two rising lines on one sensor. The row follows the last line.
    for weights, cj, rho in [
        (((Q(0), Q(0)), (Q(0), Q(0))), Q(12), Q(1, 64)),
        (((Q(3), Q(0)), (Q(0), Q(3))), Q(-1), Q(1, 8)),
        (((Q(3, 2), Q(3, 2)), (Q(1), Q(2))), Q(-1), Q(1))]:
        gamma = sum(weights[0])
        assert sum(weights[1]) == gamma
        for d, u, kappa in product([Q(1, 2), Q(9, 5)], [Q(1, 17), Q(2, 59)], [1, 25]):
            lam = u / kappa
            for a0, a1 in product(range(9), repeat=2):
                a = a0+a1
                for e in range(a+1):
                    local = sum(Q(u, kappa)*(weights[0][i]*a0+
                                      weights[1][i]*(a1-e)) for i in range(2))
                    endpoint = d*(cj*(a-e)+rho*e)/kappa
                    target = (gamma+cj)*(a-e)+rho*e
                    assert (local+(u/d)*endpoint)/lam == target
                    counts['score identities'] += 1


def nearest_samples():
    # Normalize sigma to one. On either side of each midpoint the
    # nearest sample is fixed. Check the breakpoints themselves as well.
    for omega,r in ((Q(1,128),Q(1)),(Q(1,256),Q(3,4)),(Q(1,64),Q(1,8))):
        upper=1+r/2
        E=omega*r/2
        N=ceil((1-omega)/E)
        x=[min(Q(1),omega+i*E) for i in range(N+1)]
        assert x[0]==omega and x[-1]==1
        def b(s,t):return omega/8*(1+2*t*s-t*t)
        def read(s):return s/4-omega+min(0,2*(1-s)/r)
        assert read(omega)+omega/2<0 and read(upper)+omega/2<0
        for i,t in enumerate(x):
            left=(x[i-1]+t)/2 if i else omega
            right=(x[i+1]+t)/2 if i<N else upper
            assert 0<b(1,t)<=b(1,x[N])
            assert (b(1,t)==b(1,1))==(i==N)
            for s in (left,t,right):
                assert 0<=b(s,t)<=13*omega/32
                assert (abs(s-t)<=omega*r/2 if s<=1 else t==1 and s-1<=r/2)
                assert b(s,t)==omega/8*(1+s*s-(s-t)**2)
                for j in [max(i-1,0),min(i+1,N)]:
                    assert b(s,t)>=b(s,x[j])
            counts['nearest-sample cells including ties']+=1
nearest_samples()

def bent_masks():
    # The Lean baseline allows extra offsets. Keep testing those independently.
    # For each offset vector test every intersection with the two
    # reference levels, every crossing of adjacent decisions, and
    # representatives of the open intervals. Use exact affine pieces.
    for omega,r in ((Q(1,8),Q(1)),(Q(1,9),Q(3,4))):
        u=1+r/2
        dx=omega*r/2
        K=ceil((1-omega)/dx)
        z=[min(Q(1),omega+i*dx) for i in range(K+1)]
        assert z[-1]==1 and z[-2]<1
        F=lambda x:x/4-omega
        G=lambda x:F(x)+2*(1-x)/r
        eta=min(Q(1,4),omega/2,-F(omega),-G(u))/(u+1)
        k=eta/(4*(u**2+u+1))
        gamma=k*min(1,(omega*r)**2)/16
        # A power line and its two-clause mask have the same rising slope.
        base=[(2*k*y,k*(u*u+1-y*y)+2*gamma*(y==1)) for y in z]
        assert all(0<a<eta and 0<b+gamma<eta for a,b in base)
        for phase in range(4):
            shifts=[gamma*(i%3==phase or phase==3)/2 for i in range(K+1)]
            lines=[(a,b+t) for (a,b),t in zip(base,shifts)]
            breaks={Q(-1),Q(0),omega,Q(1),u,Q(2),*z}
            for pairs in (base,lines):
                for j,(a,b) in enumerate(pairs):
                    for c,d in pairs[:j]:
                        breaks.add((d-b)/(a-c))
                    breaks.add((omega-b)/(a+Q(1,4)))
                    breaks.add((omega-2/r-b)/(a+Q(1,4)-2/r))
            samples=sorted(breaks)
            samples+=[(x+y)/2 for x,y in zip(samples,samples[1:])]
            for x in samples:
                f=F(x);g=G(x);W=min(f,g)
                bs=[a*x+b for a,b in base]
                move=[a*x+b for a,b in lines]
                ref=max(Q(0),f-g)
                assert max(0,f+max(move)-g-move[-1])==ref
                active=min(f+max(move),g+move[-1])
                assert active==W+max(move)
                cold=max(0,W+max(bs))
                if active>cold:
                    i=move.index(max(move))
                    assert shifts[i]>0
                    assert active==min(f+move[i],g+move[i])
                    counts['active raised masks']+=1
                for i,t in enumerate(shifts):
                    if t<=0:continue
                    mask=W+move[i]
                    assert mask-t<=cold
                    extra=mask+gamma/2
                    if extra>cold:
                        assert omega<x<u
                        if x<=1:assert abs(x-z[i])<omega*r
                        else:assert i==K
                        assert extra<=W+omega/2 and extra<3*x/8
                        counts['strict gaps from one extra half-offset']+=1
                counts['affine endpoint and interior probes']+=1
    assert counts['strict gaps from one extra half-offset']>0 and counts['active raised masks']>0

def selection():
    # Accumulate V_k without ever including the possible prime k+1
    # in the comparison for k. Compare the entire Boolean fold with
    # independent products on each open interval (i,k+1).
    def scan(L,R,M):
        E=R**2
        prefix=1
        top=Q(0)
        passed=True
        for k in range(L,R):
            top=max(top,Q(prefix,k**E))
            ok=top*(M*(k+1))**E<=prefix*(M+1)**E
            pairs=[]
            for i in range(L,k+1):
                P=[p for p in range(i+1,k+1) if prime(p)]
                V=prod(p**(E*(p-1)//(p*p)) for p in P)
                pairs.append((M*(k+1))**E<=V*((M+1)*i)**E)
                assert all(0<=Q(p-1,p*p)-Q(E*(p-1)//(p*p),E)<Q(1,E) for p in P)
                counts['rounded open intervals']+=1
            assert ok==all(pairs)
            passed=passed and ok
            p=k+1
            if prime(p):prefix*=p**(E*(p-1)//(p*p))
            counts['prefix steps']+=1
        return passed
    assert scan(2,3,2) and not scan(2,3,3)
    # At M=3 a premature update at 3 would incorrectly make (2,3) pass.
    assert (3*3)**9<=3**(9*2//9)*(4*2)**9
    assert [scan(2*d,3*d,3) for d in (1,2)]==[False,True]
    for L,R,M in product((2,5,7),(9,12,15),(1,3,8,32)):
        scan(L,R,M)


def end_cost():
    for r in range(1,12):
        D=Q(3,31)
        for slopes in product(range(-4,5),repeat=3):
            vals=lambda d: max(Q(i)+v*d for i,v in enumerate(slopes))
            assert r*vals(D)<=(r-1)*vals(Q(0))+vals(r*D)
            counts['finite maxima']+=1
    for b in [2,4,8,16,32]:
        for j in [216,512,1024]:
            m=b**j
            X=m*m*b**100
            N=m*b*b
            s=Q(1,32*m*b**3)
            P=Q(b,X)
            auxiliary=2*4*b*N/s+8*Q(m**5,m**32)/s
            assert auxiliary<=m*m*b**60
            DB=m*m*b**60+Q(m**5*b*X,m**8)
            assert P*DB==Q(1,b**39)+Q(b**2,m**3)
            assert (P*DB+2)/16+Q(4096,m**3)<=1
            counts['final charges']+=1


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    row_polynomial()
    selection()
    bent_masks()
    end_cost()
    for k,v in counts.items():
        print(f'{k}\t{v}')
