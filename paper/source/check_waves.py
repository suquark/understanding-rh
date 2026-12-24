"""Rational shifts, weighted squares and earlier rational-grid and sine-grid regressions."""
from cmath import exp as cexp
from fractions import Fraction as Q
from itertools import product
from math import cos, exp, expm1, floor, fsum, hypot, log, pi, sin, tau
from pathlib import Path


def check_weighted():
    from math import floor
    compressed = lambda n: ''.join((Path(__file__).parent/n).read_text().split())
    a = compressed('wiresums.tex')
    for formula in (r'R(T)+r(q_L(Z)-q_L(E))\preceqR(T[h])',r'\preceqR(T)+r(q_L(Z)+q_L(E))',
                    r'h+Z_-\leZ_++E', r'Z_+\leh+Z_-+E',
                    r'H(A)\preceqE(A)\preceqH(A)+2P_0', r'E(2A)+P_0\simeq2E(A)'):
        assert formula in a, formula
    t = compressed('quadratic.tex')
    for formula in (r'ag+pq\,bh=prx+qsy',r'm(a^2+pq\,b^2)=pr^2+qs^2',
                    r'G_{\delta/m,mN}',r'\elld\delta(n+N)/2\le1/k',
                    r'4(2+pq+m^2)B^2/k\le\epsilon',
                    "x'=g,\\y'=ph","px'+qy'=pmx"):
        assert formula in t, formula
    count=0
    for p,q in product(range(1,9),repeat=2):
        m=p+q
        for n in range(1,5):
            for i,j in product(range(-n,n+1),repeat=2):
                r,s=i+q*j,i-p*j
                assert p*r==p*i+p*q*j and q*s==q*i-p*q*j
                assert m*(i*i+p*q*j*j)==p*r*r+q*s*s
                assert max(abs(r),abs(s))<=m*n
                assert (p*r+q*s,r-s)==(m*i,m*j)
                if p==q==1:assert (r,s)==(i+j,i-j)
                count+=1
        for x,y in product(range(-3,4),repeat=2):
            g=p*x+q*y
            h=x-y
            assert g*g+p*q*h*h==m*(p*x*x+q*y*y)
            xp,yp=g,p*h
            assert (p*xp+q*yp,xp-yp)==(p*m*x,m*y)
            assert m*(p*xp*xp+q*yp*yp)==p*m*(g*g+p*q*h*h)
    assert 3*(4+2)==2*9
    # Every displacement uses just two incident sides, up to reversal.
    X,Y=(1,0),(0,1)
    D=(1,-1); negY=(0,-1)
    for i,j in product(range(-12,13),repeat=2):
        a,b=(i,j) if i>=0 else (-i,-j)
        if b<=0:p,q,x,y=a,-b,X,Y
        elif b<=a:p,q,x,y=a-b,b,X,D
        else:p,q,x,y=a,b-a,D,negY
        assert min(p,q)>=0
        assert tuple(p*u+q*v for u,v in zip(x,y))==(a,-b)
        for A,B,C in ((2,7,11),(0,1,1),(4,4,0)):
            def G(v):
                u,w=v
                return A*u*u+B*w*w+(A+B-C)*u*w
            h=tuple(u-v for u,v in zip(x,y))
            assert G((i,-j))==(p+q)*(p*G(x)+q*G(y))-p*q*G(h)

    for d,n in product((Q(1,2),Q(1,5),Q(1)),range(1,6)):
        for t in [Q(j,10) for j in range(-17,18)]+[(j-Q(1,2))*d for j in range(-n,n+1)]:
            optimum=max(j*d*t-(j*d)**2/2 for j in range(-n,n+1))
            assert optimum==d*sum(max(0,abs(t)-(j-Q(1,2))*d) for j in range(1,n+1))
    k=16
    f=lambda t:-log(-expm1(-t))
    delta=1/(k*k)
    A=[f((j+.5)*delta) for j in range(k**3)]
    C=delta*fsum(A)
    assert C>=1/4 and f(1)+f(3)>f(5)+f(7)
    checked=0
    for q,l in product((2,6,16),(2.0**-22,1/8,3/4,1)):
        n=q*k**3
        w=delta/q/l
        vals=[f((i+.5)*w) for i in range(n)]
        assert max(vals)<=k and max(A)<=k<=n*w
        assert abs(l*l*w*fsum(vals)-l*l*C)<=1/k
        assert sum(floor(t/delta+.5) for t in vals)==sum(floor(t/w+.5) for t in A)
        checked+=1
    print(count,'exact weighted maps and inverses,',checked,'long two-mesh counts')

def check_transfer():
    from math import comb, factorial
    # M has two rows, zero or one old linear form u and one added form w.
    # Expand after translation, then cancel u(x) at the old power site.
    # Extraction of precisely the old total degree must recover w(x)^n.
    def shifted(p,n,x,y,D,E):
        s=0
        for i in range(p+1):
            j=p-i
            a=comb(p,i)*(-2*x+y)**i
            for h,k in product(range(j+1),range(n+1)):
                d=h+k
                e=j+n-d
                if d>=D and e>=E:
                    s+=a*comb(j,h)*2**h*(-1)**(j-h)*comb(n,k)*3**k*2**(n-k)*comb(d,D)*comb(e,E)*x**(d-D)*y**(e-E)
        return s
    total=0
    for p,n,x,y in product(range(5),range(4),range(-1,3),range(-1,3)):
        for D in range(p+1):
            E=p-D
            observed=shifted(p,n,x,y,D,E)
            expected=comb(p,D)*2**D*(-1)**E*(3*x+2*y)**n
            assert observed==expected
            # Divided powers differ on the retained coordinates by the same factor.
            assert Q(observed*factorial(D)*factorial(E),factorial(p)*factorial(n))==Q(2**D*(-1)**E*(3*x+2*y)**n,factorial(n))
            if E: assert shifted(p,n,x,y,D,E-1)==0
            total+=1
    print(total,'two-row transfer entries including the empty old list')

def check_sphere():
    text=''.join((Path(__file__).parent/'profiles.tex').read_text().split())
    for a in (r'k_d(x)&=d-3x_++4(x-d)_+-(x-2d)_+',
              r'3R^2-4(R-d)^2+(R-2d)^2=4dR',
              r'16s(12n+1)^2\le\taun^2d',r'4L\tauH_{a/4}+2LH_{M/4}',
              r'|u-v|\le\eta^2/(1+|Y|)',r'C_Y=8(1+2/|Y|)',
              r'10\etaH_{\eta/4}\sum_Y|w_Y|C_Y'):
        assert a in text,a
    coeff=(-3,4,-1)
    assert sum(map(abs,coeff))==8
    count=0
    for d in (Q(1,8),Q(1,2),Q(1),Q(13,5)):
        for i in range(67):
            r=d*i/19
            val=d+sum(m*max(r-j*d,0)**2/(4*r) for j,m in enumerate(coeff)) if r else d
            want=d-3*r/4 if r<=d else max(2*d-r,0)**2/(4*r)
            assert val==want and val>=0
            if r>=2*d: assert val==0
            if r<=d: assert val>=d/4
            count+=1
    for k in range(10):
        n=1
        t=Q(1,2**k)
        while 8*(12*n+1)**2>t*n**3:n*=2
        assert n<=2*1352/t
        assert 16*Q(1,2*n)*(12*n+1)**2<=t*n*n
    print(count,'sphere projections for the three changes of slope, including the disk boundary')


def check_midpoints():
    from math import ceil, sqrt, isqrt
    def sqrt_approx(x,d):
        n=(x*d*d).__floor__()
        assert n>=0
        y=Q(isqrt(n),d)
        assert y*y<=x<(y+Q(1,d))**2
        return y
    # Exact dyadic directions from interval half-angles.
    def arc(n,j,d):
        if n==1:return (Q(1),Q(1))
        l,h=arc(n//2,j%(n//2),d)
        lo=sqrt_approx((1+l)/2,d)
        hi=min(Q(1),sqrt_approx((1+h)/2,d)+Q(1,d))
        return (lo,hi) if 4*j<=n or 4*j>=3*n else (-hi,-lo)
    def mid(n,j,tol):
        d=8
        while True:
            l,h=arc(2*n,2*j+1,d)
            if h-l<=tol:return (l+h)/2
            d*=2
    # Exact rational examples of the finite construction on a small grid.
    # These grid sizes check the arithmetic only. They are not convergence thresholds.
    runs=0
    for n in (4,8,16):
        for j in range(n):
            z=Q(2*j+1,n)-1
            p=sqrt_approx(1-z*z,1<<20)
            for i in range(n):
                q=Q(1,1<<16)
                x=mid(n,i,q)
                y=mid(n,(n//4-i-1)%n,q)
                angle=tau*(i+.5)/n
                assert abs(x-cos(angle))<q and abs(y-sin(angle))<q
                assert max(abs(x*p),abs(y*p))<=1
                runs+=1
    if not runs:raise ValueError('No dyadic trials')
    # The column of a deleted term is zero. The remaining columns
    # amount to subtracting a single affine function at the origin.
    tests=0
    for eta in (Q(1,2),Q(1,4),Q(1,8)):
        vals=[eta*Q(i,2) for i in range(-6,7)]
        for t,b,e in product(vals,vals,(-1,0,1)):
            c=b+e*eta**2
            for u in (Q(-1), Q(-1,3), Q(0), Q(7,9), Q(1)):
                x=u*t
                for v in (u,max(-1,u-eta**2),min(1,u+eta**2)):
                    y=v*t
                    active=abs(c)>=eta
                    actual=max(x-b,0)
                    val=max(y-c,0) if active else Q(0)
                    line=(y-c if c<0 and active else Q(0))
                    sig=1 if c>=0 else -1
                    gate=max(sig*y-abs(c),0) if active else Q(0)
                    assert val-line==gate
                    if abs(t)<=eta:assert gate==0
                    if not active:assert abs(b)<=2*eta
                    loss=eta**2*(1+abs(t))+(abs(t)+eta)*(abs(b)<=2*eta)
                    assert abs(val-actual)<=loss
                    r=abs(t)
                    if r>=eta:
                        ratio=r/eta
                        small=x/ratio
                        chord=actual-max(-b,0)-ratio*(max(small-b,0)-max(-b,0))
                        assert abs(chord-gate)<=5*eta*r+2*r*(abs(b)<=2*eta)
                    tests+=1
    print(runs,'dyadic projected samples and',tests,'discarded and retained thresholds, including equality')


def check_grid():
    def w(t):
        return 1/((1+t*t)*(1+4*t*t))
    count=0
    for R in (2,3,4):
        extent=2*R**7
        d=range(-extent,extent+1)
        V=lambda j:w(j/R**2)
        total=fsum(V(i) for i in d)
        assert total>=R**2/10
        for x in (-R,-R+1/(7*R**6),-1,-1.5/R**6,-.1/R**6,0,1/(2*R**6),1,R):
            k=floor(R**6*x)
            m=fsum(V(i-k) for i in d)
            p=fsum(w(R**4*(x-i/R**6)) for i in d)
            assert abs(m-total)<=10/R**13+2e-12
            assert abs(m-p)<=2 and abs(p/total-1)<=30/R**2
            count+=1
        assert (4*R**7+1)**2*3*R*100<=10**4*R**15
        N=R**21
        b=Q(2*R**5,N)
        assert 6*10**4*R**11*(9+3)*b*b<=Q(3*10**6,N)
        assert 2*(10**5+3*10**6)<10**7 and b/(2*R**4)==Q(1,R**20)
        assert 3*10**4*4*2<=10**6
    print(count,'finite plane grids, with both endpoints and negative shifts')

def check_secants():
    q=lambda t:1/(1+t*t)
    w=lambda t:q(t)*q(2*t)
    sec=lambda x,y:(1-x*y)*q(x)*q(y)
    k=lambda x:2*q(x)**2-q(x)
    dk=lambda x:(4*q(x)-1)*(-2*x*q(x)**2)
    args=[Q(i,5) for i in range(-11,12)]+[Q(-23),Q(29)]
    b=Q(1,4)
    cuts=8
    count=0
    for x,y in product(args,repeat=2):
        assert 3*w(x)==4*q(2*x)-q(x)
        mid=(x+y)/2
        assert 2*sec(x,y)==sec(x,mid)+sec(mid,y)
        assert abs(sec(x,y)-k(mid))<=((y-x)/2)**2
        assert (y-x)*sec(x,y)==y*q(y)-x*q(x)
        assert sec(x,y)+sec(x,-y)==2*q(x)*q(y)
        assert (sum(a*b*(sec(j*x,l*y)+sec(j*x,-l*y)) for a,j in [(-1,1),(4,2)]
                    for b,l in [(-1,1),(4,2)]))==18*w(x)*w(y)
        for n in (1,2,4,7,8):
            mesh=[x+i*(y-x)/n for i in range(n+1)]
            assert sum(map(sec,mesh,mesh[1:]))==n*sec(x,y)
            assert abs(sum(map(k,mesh[:-1]))-n*sec(x,y))<=4*abs(x-y)
            mids=[(l+r)/2 for l,r in zip(mesh,mesh[1:])]
            assert abs(sum(map(k,mids))/n-sec(x,y))<=((y-x)/(2*n))**2
            count+=1
        assert abs(w(x)-w(y))<=3*abs(x-y)*max(w(x),w(y))
    # Check the older tangent convention for regression, then the central chord.
    # Every additional chord is a pair of positive parts at strictly positive knots.
    samples=args+[i*b for i in range(-cuts,cuts+1)]
    lines=0
    for x in args:
        slopes=[]
        for sign in (-1,1):
            for i in range(1,cuts):
                a=i*b
                m=(k(x+sign*(a+b))-k(x+sign*a))/b-sign*dk(x)
                assert abs(m)<=6
                slopes.append((m,sign,a))
        for s in samples:
            z=sum(m*(max(0,sign*s-a)-max(0,sign*s-a-b)) for m,sign,a in slopes)
            assert abs(z)<=6*abs(s)
            if abs(s)<=b:assert z==0
            err=k(x+s)-k(x)-dk(x)*s-z
            if abs(s)<=b*cuts:assert abs(err)<=33*b*b
            if b<=abs(s)<=b*cuts and s%b==0:
                t=b if s>0 else -b
                assert err==k(x+t)-k(x)-t*dk(x)
            lines+=1
    # Use the odd knots and continue along the end chords.
    for u in args:
        nodes=[j*b for j in range(-cuts-1,cuts+2,2)]
        vals=[k(u+j) for j in nodes]
        inner=[(r-l)/(2*b) for l,r in zip(vals,vals[1:])]
        slopes=[inner[0],*inner,inner[-1]]
        assert max(map(abs,slopes))<=2
        c=slopes[len(nodes)//2]
        for s in samples+[j*b/3 for j in range(-3*cuts,3*cuts+1)]:
            v=(k(u+b)+k(u-b))/2+c*s
            rem=sum((slopes[j+1]-slopes[j])*max(0,(s-t) if t>0 else (t-s))
                    for j,t in enumerate(nodes))
            if abs(s)<=b: assert rem==0
            assert abs(rem)<=4*abs(s)
            value=v+rem
            if s<nodes[0]: assert value==vals[0]+inner[0]*(s-nodes[0])
            elif s>nodes[-1]: assert value==vals[-1]+inner[-1]*(s-nodes[-1])
            else:
                left=max(0,sum(t<s for t in nodes)-1)
                x,y=nodes[left:left+2]
                assert x<=s<=y
                assert value==(k(u+x)*(y-s)+k(u+y)*(s-x))/(y-x)
                assert abs(value-k(u+s))<=3*(s-x)*(y-s)
            lines+=1
    print(count,'exact secant decompositions, including equal endpoints, and',lines,'polygonal evaluations')

# Separate regression tests for the former trigonometric construction.
def phase(u):
    return cexp(1j*tau*u)


def assert_close(a, b, tol=2e-10):
    assert abs(a-b) <= tol*(1+abs(b)), (a,b)


def sine(n,u):
    return sum(sin(pi*r/n)*phase(r*u) for r in range(1,n))


def band(n,x):
    return sum(phase(j*x) for j in range(n))


def window(n,x):
    return band(n,x)-band(n,x-1/n)


def check_weights():
    total=0
    worst=0
    for n in [4,8,16,64,128]:
        for t in [0,0.125,-0.03125,0.00002,0.013,0.1777,0.25]:
            for j in range(-n//2+1,n//2+1):
                s=t-j/n
                A=window(n,s)
                equivalent=2j*sine(n,s-1/(2*n))
                alternate=(phase(s)-phase(s-1/n))*band(n,s-1/n)
                diff=max(abs(A-equivalent),abs((1-phase(s))*A-alternate))
                if t==0:
                    expected=(n if j==0 else (-n if j==-1 else 0))
                    diff=max(diff,abs(A-expected))
                assert diff<5e-11
                worst=max(worst,diff)
                total += 1
            assert abs(sum(abs(window(n,t-j/n))**2/(2*n*n) for j in range(n))-1)<1e-11
    print(total,'band identities checked. Maximum numerical error',worst)


def integrate(f,lo,hi,n=16000):
    step=(hi-lo)/n
    return step/3*(f(lo)+f(hi)+fsum((2 if i%2==0 else 4)*f(lo+i*step)
                                    for i in range(1,n)))


def check_law():
    for k in range(1,100):
        w=Q(k,100)
        D=lambda z:z*(1+z)/(1-z)**3
        assert D(w)/8 - D(w*w) == w*(1-w)/(8*(1+w)**3)
    print('99 exact rational doubling identities')
    for t,d_ratio in product((0.5,1,4),(.5,1.25,3,10)):
        d=t*d_ratio
        def a(s):
            return exp(-s/t)/(t*expm1(-s/t))**2
        def minus_derivative(r):
            q=exp(-r/t)
            return q*(1+q)/(-t*expm1(-r/t))**3
        assert_close(integrate(minus_derivative,d,48*t),a(d),1e-8)
        assert_close(integrate(a,d,48*t),1/(t*expm1(d/t)),1e-8)
        assert_close(integrate(lambda s:(s-d)*a(s),d,48*t),-log(-expm1(-d/t)),1e-8)
    assert_close(integrate(lambda x:cos(x)**2/pi,-pi/2,pi/2),.5)
    print('12 scales and thresholds for annuli, tails, and wire integrals. Plane factor 1/2.')


def check_steps():
    count = 0
    for k in [2, 8, 16, 128]:
        b = Q(1,k)
        for x in [b*j/3 for j in range(-3*k-3,3*k+4)]:
            y=abs(x)
            dx=[max(0,y-j*b)-max(0,y-(j+1)*b) for j in range(k)]
            assert sum(dx)==min(y,b*k)
            assert all(v==max(0,min(y,(j+1)*b)-j*b) for j,v in enumerate(dx))
            for phase0 in [0,0.125,0.4]:
                alpha=phase0 if x>=0 else -phase0
                f=lambda s:cos(tau*(s+alpha))
                slope=lambda s:-tau*sin(tau*(s+alpha))
                z=fsum((slope(j*b)-slope(0))*l for j,l in enumerate(dx))
                if y<=b:
                    assert z==0
                assert abs(z)<=2*tau*y+1e-12
                if y<=1:
                    val=f(y)-f(0)-k*(f(y/k)-f(0))
                    assert abs(z-val)<=2*tau*tau*b*y+1e-11
                count+=1
    print(count,'derivative sums on the two rays including endpoints')


def check_example():
    R=2
    n=R**4
    step=4*R/n
    gr=[j*step for j in range(-n//2+1,n//2+1)]
    def masses(p):
        return [abs(window(n,(p-x)/(4*R)))**2/(2*n*n) for x in gr]
    def h(x,y):
        return max(0,2*y-3,3*x-4)
    for x,y in product([0.0,0.054,1.75,-1.375],repeat=2):
        u,v=masses(x),masses(y)
        T=fsum(h(a,b)*i*j for a,i in zip(gr,u) for b,j in zip(gr,v))
        assert_close(sum(u),1)
        assert_close(sum(v),1)
        if x==y==0:
            assert_close(T,0)
        if x in gr and y in gr:
            assert_close(T,fsum(h(a,b) for a in [x,x-step] for b in [y,y-step])/4)
    print('16 grid averages of the maximum of three affine functions')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Use Python with assertions enabled')
    check_weighted()
    check_transfer()
    check_sphere()
    check_midpoints()
    check_grid()
    check_secants()
    check_weights()
    check_steps()
    check_example()
    check_law()
