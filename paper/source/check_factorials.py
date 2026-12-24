"""Coefficient valuations, divided powers, the product mask and signed intercepts."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from itertools import product
from math import factorial, comb, prod

def val(p,x):
    x=F(x)
    assert x
    a,b=x.numerator,x.denominator
    v=0
    while a%p==0:
        v+=1
        a//=p
    while b%p==0:
        v-=1
        b//=p
    return v


def remainder_test():
    """Expand every coefficient, including the unrecovered powers of A and B.
    Use A^q=X and B^q=x-X for a formal X. Never specialize X to a number.
    """
    from collections import Counter
    entries=0
    for p,q in ((2,2),(3,3),(5,5),(7,7),(2,4),(2,8),(3,9)):
        for x in (-2,0,1,2,5):
            row=Counter({(0,0,0):1})
            for n in range(3*q+7):
                for v in row.values():
                    assert not v%p**(n//q),(p,q,n,x,v)
                    entries+=1
                projected=Counter()
                for j in range(n//q+1):
                    for i in range((n-q*j)//q+1):
                        t=comb(n,q*j)*comb(n-q*j,q*i)*(-1)**(q*(i+j))*x**(n-q*(i+j))
                        for k in range(j+1):
                            projected[i+k]+=t*comb(j,k)*(-1)**k*x**(j-k)
                assert all(row[0,0,i]==projected[i] for i in range(n//q+1))
                if q==3 and n==6 and x==2:
                    # The formal variable X is the first summand, not the row variable Y.
                    assert [projected[i] for i in range(3)]==[-252,36,-18]
                    for y in range(-5,6):
                        assert sum(v*(2+y)**i for i,v in projected.items())==9*(-28-4*y-2*y*y)
                new=Counter()
                for (i,j,k),v in row.items():
                    new[i,j,k]+=x*v
                    new[(i+1)%q,j,k+(i==q-1)]-=v
                    if j+1<q:
                        new[i,j+1,k]-=v
                    else:
                        new[i,0,k]-=x*v
                        new[i,0,k+1]+=v
                row=new
    return entries


def exchange_test():
    """Same coefficient before and after the change to divided powers."""
    count=0
    assert -comb(9,3)==-84 and val(3,F(factorial(9),factorial(3)))==3
    for d in range(33):
        for i in range(d+2):
            for j in range(d+2):
                g=d-i-j
                for x in (-1,0,2):
                    left=comb(d,i)*comb(max(0,d-i),j)*(-1)**(i+j)*x**max(0,g)
                    right=0 if g<0 else F(factorial(d)*(-1)**(i+j)*x**g,
                                    factorial(g)*factorial(i)*factorial(j))
                    assert left==right
                    count+=1
    for i,j in product(range(12),repeat=2):
        assert F(1,factorial(i)*factorial(j))==F(comb(i+j,i),factorial(i+j))
    # Translate a polynomial whose coefficients are supplied in the divided basis.
    for top in range(10):
        for d in range(top+1):
            for w in (-3,0,2):
                a=[(-2)**i for i in range(top+1)]
                shifted=sum(F(a[i]*comb(i,d)*w**(i-d)*factorial(d),factorial(i))
                            for i in range(d,top+1))
                assert shifted==sum(F(w**j*a[d+j],factorial(j)) for j in range(top-d+1))
    return count


def pair_test():
    # Coefficient of X^i Y^j u^r v^s, where X=x, Y=y V.
    # Independent expansion of the two exponent sums. Compare exp(-(u-X)(v-Y)) exp(XY)
    # with exp(-uv) exp(Xv) exp(Yu).
    count=0
    for i,j in product(range(13),repeat=2):
        for k in range(-min(i,j),6):
            r,s=k+j,k+i
            total=F(0)
            for a in range(min(i,j)+1):
                b=k+i+j-a
                assert b+a==s+j   # same degree in the two expansions of the identity
                total+=F((-1)**(b+i+j)*comb(b,i-a)*comb(b,j-a),
                         factorial(b)*factorial(a))
            assert total==(0 if k<0 else F((-1)**k,
                          factorial(k)*factorial(i)*factorial(j)))
            count+=1
    assert val(3,F(1,factorial(9)))+F(9,2)==F(1,2)
    return count


def joint_power_test():
    from pathlib import Path
    body=''.join((Path(__file__).resolve().parent/'coefficients.tex').read_text().split())
    for token in (r'\min(L*K,H*M)',r'xy-XV=x(y-V)+(x-X)V',
                  r'X_1-X_2=(x-X_2)-(x-X_1)=D_1+D_2',
                  r'X=X_1-D_1=X_2+D_2',r'L-\epsilon-a\beta_p',
                  r'\lambda(\logp)h(p-1)d_p',r'D_H-Nh(p-1)d_p',
                  r'\binomnr\binom{n-r}{pj}=\binomn{pj}\binom{n-pj}r',
                  r'=\binom{r+pj}{pj}\binomn{r+pj}',
                  r'(-U)^jC_{n-r-j}(x;x_0,x_1)',r'4G^2}{Nd^2}',
                  r'\binomd{pj}\binom{d-pj}{pi}(-1)^{p(i+j)}a^ib^jz^{d-p(i+j)}',
                  r'v_p(C_d(x;a,b))\ge\floor{d/p}\ge(d-p+1)d_p',
                  r'p^{\lfloor(n-r-j)/p\rfloor}'):
        assert token in body,token
    # Independent of the two local maps, check both allocations of indices.
    for p,n in product((2,3,5,7),range(30)):
        for r in range(n+1):
            for j in range(1+(n-r)//p):
                assert comb(n,r)*comb(n-r,p*j)==comb(n,p*j)*comb(n-p*j,r)
                assert comb(n,r)*comb(n-r,p*j)==comb(r+p*j,p*j)*comb(n,r+p*j)
    # Additional independent regressions for the two bases.
    model=''.join((Path(__file__).resolve().parent/'wiresums.tex').read_text().split())
    for token in (r'\binomDke_{D-k}',r'(-1)^i\binom{i+l}ie_{i+l}',r'w^{\mathbfq}(Y+x)',
                  r'\sum_ie_i-\sum_jp_j\ge0'):
        assert token in model,token
    # The next univariate identity is the empty-list case with x and y interchanged.
    # Use [V^[r]]exp((x-U)V)=(x-U)^r exactly after inserting
    # exp(-(x-U)yH) against exp(xyH). No assumption that x(0)=0.
    done=0
    for r,j in product(range(10),repeat=2):
        for d in range(r+j+2):
            # [U^d H^[j]] (x-U)^r exp(xyH) exp(-(x-U)yH)
            # after removing the common factor y^j x^(r+j-d).
            inserted=sum((-1)**(d+i)*comb(j,i)*comb(r+i,d)
                         for i in range(j+1))
            # [V^[r] U^d H^[j]] exp(-UV) exp(xV) exp(yHU).
            after=(-1)**(d-j)*comb(r,d-j) if d>=j else 0
            assert inserted==after
            if d<=r+j:
                for x in (0,1,-3):
                    lhs=sum((-1)**(d+i)*comb(j,i)*x**(j-i)*comb(r+i,d)*x**(r+i-d)
                            for i in range(max(0,d-r),j+1))
                    assert lhs==after*x**(r+j-d)
            done+=1
    # Compare [U^d Z1^a Z2^b eta^[j]] (y-U-Z1-Z2)^r exp(U x eta)
    # with extraction at V^[r] using (-V)^[a](-V)^[b] in the divided basis.
    for r,j,d,a,b in product(range(10),range(4),range(13),range(5),range(5)):
        q=d-j
        rem=r-q-a-b
        for y in (0,2,-3):
            left=0 if min(q,rem)<0 else ((-1)**(q+a+b)*comb(r,a)*comb(r-a,b)*
                     comb(r-a-b,q)*y**rem)
            right=0 if min(q,rem)<0 else F(factorial(r)*(-1)**(q+a+b)*y**rem,
                     factorial(a)*factorial(b)*factorial(q)*factorial(rem))
            assert left==right
            done+=1
    for k,p,C in product(range(2,8),(3,5,7,11),(F(1,9),F(4,5),F(3))):
        if k>=p:continue
        beta=F(p-1,p*p)
        for gap in (C/9,C/2,C*8/9):
            d0=k*beta-C+gap
            for i in range(4):
                di=d0-i
                bi=di-(k-1)*beta-gap/(i+4)
                b0=d0-(k-1)*beta-gap/4
                assert -b0<C-beta and (not i or -b0<-bi)
                assert di-bi>=(k-1)*beta
                assert di-k*beta+(-bi+beta)>=0
                assert k*beta+gap-di+bi>beta
                done+=1
    # The two coefficients needed to share the local calculation.
    for i,j in product(range(9),repeat=2):
        for divided in (0,1):
            m=comb(i+j,i)**divided
            s=comb(i+j,i)**(1-divided)
            assert F(1,(factorial(i)*factorial(j))**divided)==F(m,factorial(i+j)**divided)
            assert F(comb(i+j,i),factorial(i+j)**divided)==F(s,(factorial(i)*factorial(j))**divided)
            done+=1
    return done


def signed_test():
    # Units of ell_p for intercepts. Mixed U^d V^[e] extraction cancels e!.
    count=0
    assert -2*F(4,25)==-F(8,25) and 3*(-2*F(4,25))==-F(24,25)
    for r in range(10):
        # Residual factor only. Expand exp(-UV) U^r and extract V^[e].
        series={(r+i,i):F((-1)**i,factorial(i)) for i in range(10)}
        for d,e in product(range(19),range(10)):
            actual=factorial(e)*series.get((d,e),0)
            assert actual==(-1)**e*int(d==e+r)
    for p in (2,3,5,7,11,13,17):
        dp=F(p-1,p*p)
        for j in range(20):
            multiplier=F(factorial(p*j),p**j*factorial(j))
            assert multiplier==prod(i for i in range(1,p*j+1) if i%p) and val(p,multiplier)==0
            assert j//p-j*dp>=-(p-1)*dp
        for a in range(1,p):
            assert 1-a*dp>=0
            for d,i,j in product(range(5),repeat=3):
                g=d-i-j
                if g<0:
                    continue
                # Power d becomes a row and the old row indices i,j become powers.
                A0,A1,A2=-3,1,2
                before=d*A0-i*A1-j*A2
                after=-d*(-A0+a*dp)+i*(-A1+a*dp)+j*(-A2+a*dp)
                assert after-before==-a*dp*g
                local=-d*(-A0+a*dp-a*dp)+i*(-A1+a*dp-a*dp)+j*(-A2+a*dp-a*dp)
                assert local==before
            for b in range(1,p-a):
                assert -(a+b)*dp+a*dp==-b*dp
                C,rho=F(3),F(1,2)
                U,V,power=C-a*dp,a*dp-C+rho,-a*dp
                for e,r in product(range(10),repeat=2):
                    d=e+r
                    score=-d*U-e*V+r*power
                    assert score==-(rho*d+(C-rho)*r)
                    assert -d*(U+a*dp)-e*(V-a*dp)+r*(power+a*dp)==score
                    count+=1
    return count


if __name__=='__main__':
    for f in (remainder_test,exchange_test,pair_test,joint_power_test,signed_test):
        print(f.__name__,f())

# The same finite examples for both coefficient conventions.
from functools import lru_cache
from math import log1p, expm1

def plus(a,b):
    return tuple((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b))))

def scalar(a,c):
    return tuple(x*c for x in a)

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return tuple(c)

@lru_cache(None)
def pw(a,n):
    return (1,) if not n else mul(a,pw(a,n-1))

def nz(poly):
    return {d:y for d,y in enumerate(poly) if y}

def check_transfer(div):
    # Old row t and fresh model rows Y,Z. H is a polynomial
    # retained with exponent one. Check every degree in t.
    den=lambda n: factorial(n) if div else 1
    H=tuple((n+1)*(-1)**n for n in range(9))
    totals=[0,0,0]
    for x,y in [((0,1,1),(0,3,0,-1)),((0,-1,0,2),(0,0,1)),((1,-2),(1,3,1))]:
        for a,b,c,d in [(2,-1,-3,1),(1,0,1,1),(0,2,3,0),(1,1,2,2)]:
            ux=plus(scalar(x,a),scalar(y,b))
            wx=plus(scalar(x,c),scalar(y,d))
            for p,q in product(range(4),repeat=2):
                acc={}
                touched=set()
                for i in range(p+1):
                    # i powers of u(x) subtracted at the old form site.
                    l=p-i
                    sign=(-1)**i*(1 if div else comb(p,i))
                    for r,s in product(range(l+1),range(q+1)):
                        D,E=r+s,l+q-r-s
                        # Coefficient extraction on the independent rows.
                        M=comb(l,r)*a**r*b**(l-r)*comb(q,s)*c**s*d**(q-s)
                        M*=F(den(D)*den(E),den(l)*den(q))
                        assert M.denominator==1
                        for k,h in product(range(D+1),range(E+1)):
                            A,B=D-k,E-h
                            trans=1 if div else comb(D,k)*comb(E,h)
                            assert k-D==-A and h-E==-B and i+l==p
                            assert i+k+h<=p+q and D+E<=p+q
                            # A retained exponent uses multiplication, in both conventions.
                            for h0,h1 in ((i,1),(k,2),(h,3)):
                                duplicate=comb(h0+h1,h0) if div else 1
                                assert F(duplicate,den(h0+h1))==F(1,den(h0)*den(h1))
                            T=mul(pw(ux,i),mul(pw(x,k),pw(y,h)))
                            T=mul(T,H)
                            T=scalar(T,F(1,den(i)*den(k)*den(h)))
                            if not (x[0] or y[0]):
                                assert all((val*den(t)).denominator==1 for t,val in enumerate(T))
                            if M: touched.add((A,B))
                            acc[A,B]=plus(acc.get((A,B),()),scalar(T,sign*trans*M))
                for A,B in product(range(p+q+1),repeat=2):
                    actual=nz(acc.get((A,B),()))
                    if A+B<p:
                        assert not actual
                        totals[0]+=1
                        totals[1]+=int((A,B) in touched)
                    if A+B==p:
                        oldY=F(comb(p,A)*a**A*b**B*den(A)*den(B),den(p))
                        expected=scalar(mul(H,pw(wx,q)),oldY/den(q))
                        assert actual==nz(expected)
                        totals[2]+=1
    print('divided' if div else 'ordinary', 'low weights, with contributions, retained',totals)
    assert min(totals)>0


if __name__=="__main__":
    check_transfer(False)
    check_transfer(True)
    # Scalar covering. The cells are deliberately shifted into disconnected sets.
    coverage=0
    for q in [2,3,5]:
        for shifts in product(range(-2,2),repeat=3):
            cells=[tuple(F(q)**shifts[i]*(1+F((q-1)*k,3)) for k in (i,i+1))
                   for i in range(3)]
            a=min(l for l,_ in cells)
            C=max(b for _,b in cells)
            for i in range(1,7):
                for m in range(0,13):
                    y=F(q)**i*C*(1+F(m,12))
                    n=0
                    while F(q)**n*a<=y:
                        if any(l<=y/F(q)**n<=b for l,b in cells):
                            break
                        n+=1
                    assert n and F(q)**n*a<=y
                    coverage+=1
    print('shifted positive cells', coverage)
    tests=0
    for q in (2,3,5,7):
        for eps in (F(1,4),F(1,16),F(1,256)):
            A=F(2)
            K=q*A/eps
            m=lambda r:min(r,K*(r-A+eps),K*(q*A+eps-r))
            assert m(0)<0
            for j in range(-1,10):
                for k in range(37):
                    y=(1+F(k,36)*(q-1))*A*F(q)**(-j)
                    assert m(y)<=y
                    if A<=y<=q*A: assert m(y)==y
                    if m(y)>0: assert A-eps<y<q*A+eps
                    if y<=A:
                        jj=0
                        while q**jj*y<A: jj+=1
                        assert A<=q**jj*y<q*A
                        for g in (0,y/2,2*y):
                            assert min(q**jj*y,q**jj*g)/q**jj==min(y,g)
                    tests+=1
    print('strip, boundaries, scaled savings',tests)

    # A constant precision cutoff will not cover the tails at all t.
    for t in (1,2,12,100,10**5):
        for v in (F(1,16),F(32),F(10**5)):
            for eps in (F(1,4),F(1,1024)):
                R=8*v*v*t/eps
                tail=2*v*log1p(1/expm1(float(R/(2*v*t)))) if R/(2*v*t)<700 else 0
                assert 4*v*v*t/R==eps/2 and tail<=eps/2
    print('fixed-scale explicit bound and dyadic cutoff OK')
