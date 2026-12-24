"""Exact tests for the scalar rows of Sections 10 and 12.

The prime split uses one common indeterminate for the whole table.
The degree selection in F(T+U) is compared to the previous scalar sum
and independently to free-column and projected polynomial models.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path

# The proof uses base two. Additional parameters exercise the general
# identities with odd primes and large integers.
if not __debug__:
    raise SystemExit("Run without -O to enable every check.")

counts=Counter()


def source_text(filename):
    """Use the manuscript next to the script, or the working directory in review."""
    here = Path(__file__).resolve().parent
    root = here if (here/'digit-proof.tex').is_file() else Path.cwd()
    lines = (root/filename).read_text(encoding='utf-8').splitlines()
    return ''.join(''.join(line.partition('%')[0] for line in lines).split())


def check_source():
    """Check the displayed equations, including which row and which sign is used."""
    formulas = {
        'ordered.tex': (
            r'2j<N&m&m&2&1',r'2j\geN&2m-1&4m-3&C_*^8&2Jt',
            r'&K&r&\Gamma&r_i',r'\Lambda=\Gamma^r,',
            r'T_R=C_*^r\Gamma^{r-K+m}.',r'C_*^{r+2}\le\Gamma^{K-m}2^{u_j/16}',
            r's_0=y',r's_r=0\)',r'd_n=\sum_{a=0}^n\binomna(-L_x)^{n-a}s_a',
            r'T_n=\GammaQ_{\rmrow}(\GammaD_*)^{n-1}',
            r'\mathcalD(\varphi(T))=\mathcalS(\varphi(T-L_x))',
            r'\mathcalS(\varphi(T+U-A))=\mathcalD(\varphi(T+U+\Gammax))',
            r'\mathcalR(U)=\mathcalS(F(T+U-A))=\mathcalD(F(T+U+\Gammax))',
            r'c_i=\sum_{k=0}^{h-1}\binom{i+k}kw_{i+k}A^k',r'c_r=[T^r]F',
            r'F(T)=\sum_{a=K}^r\binomraT^a(\Gamma-T)^{r-a}',
            r'c_0=\Lambdax',r'c_i=2x\Gamma^{r-i}b_i',r'n-k\geK-(m-1)=m',
            r'G=\mathcalS(F)-\sum_{i=m}^rc_id_i.',
            r'F(T+\Gamma)=\Gamma^r-F(-T)',r'G-\Lambdaxy=u_a-v_a',
            r'e=u_\beta-u_\alpha=v_\beta-v_\alpha',
            ),
        'correction.tex': (
            r'\sum_{i=0}^rc_id_i=\mathcalS(F)+Y_r,',
            r'Y_r=-\sum_{k=h}^rt_kA^k',r't_k=[U^k]\mathcalR(U)',
            r'\sum_{a=K}^r\binomra(2w_*+A)^a(\Gamma+2w_*+A)^{r-a}',
            r'Y_r=\Lambdaxy-G+B_r,',r'B_r=\sum_{1\lei<m}c_id_i.',
            r'\Gamma^h|Y_r|\le(7w_*)^r',
            r'\Gamma^{h-1}|B_r|\le(2w_*)^r',
            r'p_r+Y_r=q_r+B_r',r'B_r=x\sum_{1\lei<m}b_iq_i',
            r'p_i+Y_i\equivq_i+B_i\pmod{2\Lambda}',
            r'q_i=2\Gamma^{r-i}d_i',r'=q_i+B_i+2\Lambdaxy',
            r'\lambda=\theta_ra=\begin{cases}1&a=\beta,\\\theta_r-1&a=\alpha',
            r'16m(1+2\delta)s\leV_*s\)',r'W=-2g_0D',
            r"R\cdotP'=3\ell",
            r"N_{i-1}\cdotP'=g_0(\lambdas-\theta_{i-1}\ell)",
            ),
        'pair-examples.tex': (
            r'18-32=21-35=1-15',r'z_{\rmpair}=64-2\cdot20=24',
            r'Y_r=180-220+60-6=14=32-18',
            r'21+14=35',r'1+14=15'),
        'digit-proof.tex': (
            r's_n=\mathcalD((T+L_x)^n)=\sum_{a=0}^n\binomnaL_x^{n-a}d_a',
            r'\mathcalD((T+Y)^n)=\mathcalS((T-L_-)^n)',
            r'd_n=\mathcalS((T-L_-)^n)-\sum_{a=0}^{n-1}\binomnaY^{n-a}d_a',
            r'\ell(Q)\le0',r'|\ell(Q)|\le\chi/r',r'(1+2M^2)/Z<\chi/r<\xi',
            r'\sigma_n=e_*-\rho+n\xi',r"\sigma_{m-1}+\xi'=1+\rho",
            r'k=\min(m,n)\)',r'\ell(P)\gee_*',
            r's\le\sigma_n\LongrightarrowH_f(P)\geC',
            r"s\le\sigma_{n-1}+\xi'\LongrightarrowL_f(P)\geC",
            r'\min(m,a+h)=\min(m,n)',r'\min(L_{d_1}*K_Y*K_Y,H_{d_1}*M_Y*K_Y)',
            r"\sigma_j+\xi'-\xi=\sigma_{j-1}+\xi'",
            r"\sigma_j+\xi'-\xi'=\sigma_j",
            r'r\Deltae_*\ge(1-2\rho)e_*>\tfrac12-2\rho>r\xi+3\chi',
            r'\ell(P-Q)\gee_*-\chi>1/3',r'h(\Deltae_*-\xi-3\chi/r)>0',
            r's_Q<h\xi',r'|\ell(Q)|\leh\chi/r',
            r'\ell(P-Q)\ge1/2-4\chi>e_*',r"s-s_Q\le1+2\chi<1+\rho\le\sigma_{a-1}+\xi'",
            r'G=\mathcalS(F)-\sum_{a=m}^rc_ad_a.',
            r'm\lea<r\)',r'c_r=[T^r]F',
            r'R_a=\Lambdab_a+u_a,',
            r'S_a=\Lambdaf_a-v_a',
            r'R_a+S_a=G',
            r'\Lambdaf-e=R_\alpha-R_\beta=G-R_\beta-S_\alpha=S_\beta-S_\alpha',
            r'\ell\leas',
            r'\ell\geas',
            r'2^j/\Lambda',
            r'3s/4+1/(16bp)',r'1\les/t\le1+\tau'),
    }
    for filename, tokens in formulas.items():
        text = source_text(filename)
        for value in tokens:
            assert value in text, (filename, value)
            counts['scalar manuscript formulas'] += 1
        for old in (r'\Gamma^{r+h-1}', r'\GammaAz', r'\mathcalS(H_hF)', r'k=\min(m,u)'):
            assert old not in text, (filename, old)


# These arithmetic regressions below retain the independent free-column
# comparison. The scalar construction itself uses no free column index.
def step(v,L,D):
    """L I - D sigma. The missing entry before column one is zero."""
    return [L*z-D*t for z,t in zip(v,[0]+v[:-1])]


def action(v,n,L,D):
    # Choose every subset of the n factors supplying a shift.
    weights=[comb(n,a)*(-D)**a*L**(n-a) for a in range(min(n+1,len(v)))]
    return [sum(weights[a]*v[i-a] for a in range(min(n,i)+1)) for i in range(len(v))]


def mixes(rows,L,D):
    r,h=len(rows)-1,len(rows[0])
    out=[[0]*h for _ in rows]
    for k,row in enumerate(rows):
        for n in range(k,r+1):
            for i,z in enumerate(action(row,n-k,L,D)):
                out[n][i]+=comb(n,k)*z
    return out


def weight(v,gamma):
    return sum(gamma**a*z for a,z in enumerate(reversed(v)))


def symbolic_cut(s,d,L,D,gamma):
    """Compare each power of Y with -L_-=Y-L."""
    h=len(s[0])
    for n in range(len(s)):
        for a in range(n+1):
            lhs=[0]*h
            rhs=[0]*h
            for k in range(n-a+1):
                shifts=n-k-a
                factor=comb(n,k)*comb(n-k,a)
                for i in range(h):
                    if i>=shifts:
                        lhs[i]+=factor*(-D)**shifts*d[k][i-shifts]
                    rhs[i]+=factor*(-L)**shifts*s[k][i]
            assert lhs==rhs,(n,a)
            assert weight(lhs,gamma)==weight(rhs,gamma)
            counts['formal cut column coefficients']+=h
            counts['formal cut weighted sums']+=1
    for low in (-L,0,1,L,L+2):
        high=L-low
        assert mixes(d,high,D)==mixes(s,-low,0)
        counts['specializations of the common cut']+=1


def one_cut(s,d,L,D,gamma):
    """Expand individual shift paths to recover the same earlier rows."""
    h=len(s[0])
    for low in (-1,0,1,L,L+2):
        Y=L-low
        sp=mixes(s,-low,0)
        for n,v in enumerate(d):
            residue=sp[n][:]
            for a in range(n):
                for j in range(min(h,n-a+1)):
                    t=n-a-j
                    q=comb(n,a)*comb(n-a,j)*(-D)**j*Y**t
                    for i in range(h-j):
                        residue[i+j]-=q*d[a][i]
                        counts['one-cut monomial entries']+=1
            assert residue==v and weight(residue,gamma)==weight(v,gamma)
            counts['one-cut row identities']+=1


def vector_case(m,h,gamma,x,y,A,mode):
    assert h in (1,m)
    r=m if h==1 else 4*m-3
    K=m+h-1
    b=majority_power(h,m)
    bx=[sum(comb(n,i)*b[n]*x**(n-i) for n in range(i,r+1)) for i in range(r+1)]
    assert not any(b[:K]) and bx[0]==x and b[r]==bx[r]
    assert all(z%2==0 for z in bx[1:K])
    L,D=gamma*x+A,gamma*A
    start=[y]+[0]*(h-1)
    s=[start]+[[(3*n+7*i)%11 if mode and i<=n else 0 for i in range(h)]
               for n in range(1,r)]+[[0]*h]
    d=mixes(s,-L,-D)
    assert mixes(d,L,D)==s
    t=mixes(s,-A,-D)
    assert t==mixes(d,gamma*x,0)
    power=start
    for n,(sn,dn,tn) in enumerate(zip(s,d,t)):
        assert not any(sn[n+1:]) and not any(dn[n+1:]) and not any(tn[n+1:])
        for row in (sn,dn,tn):
            assert weight(step(row,1,gamma),gamma)==row[-1]
            counts["telescoping weighted rows"]+=1
        assert power==action(start,n,L,D)
        if n>=K:
            for i in range(h):
                assert n-i>=m
                assert power[i]==comb(n,i)*(-D)**i*L**(n-i)*y
                counts['terminal entries with at least m factors']+=1
        if n==3 and h>=2:
            assert power[1]==-3*gamma*A*L**2*y
        power=step(power,L,D)
    symbolic_cut(s,d,L,D,gamma)
    one_cut(s,d,L,D,gamma)
    sw,dw,tw=([weight(row,gamma) for row in table] for table in (s,d,t))
    assert sw[0]==dw[0]==tw[0]==gamma**(h-1)*y
    lam=gamma**(r+h-1)
    G=sum(gamma**(r-n)*(b[n]*sw[n]-bx[n]*dw[n]) for n in range(K,r+1))
    Y=sum(gamma**(r-n)*b[n]*(tw[n]-sw[n]) for n in range(K,r+1))
    B=sum(gamma**(r-k)*bx[k]*dw[k] for k in range(1,K))
    assert Y-B==lam*x*y-G
    if h>1:
        assert B==0
    if gamma==2 and h==1:
        known=[0]*r
        for j in range(r):
            base=1<<j
            new=known.copy()
            for i in range(j+1,r+1):
                prev=sum(comb(i,k)*(2*x)**(i-k)*known[k] for k in range(1,i))
                if i==r:
                    assert prev%(2*base)==B%(2*base)
                else:
                    new[i]=(tw[i]-prev)%(2*base)
                    assert new[i]==dw[i]%(2*base)
                counts['simultaneous bit checks']+=1
            known=new
        # Only the final row remains at modulus 2^(r+1).
        assert sum(comb(r,k)*(2*x)**(r-k)*known[k] for k in range(1,r))%(2*lam)==B%(2*lam)
    choices=(0,1,lam-1,lam,2*lam-1,2*lam,2*lam+1)
    for ub,ua in product(choices,repeat=2):
        vb=lam*x*y-G+ub
        va=lam*x*y-G+ua
        e=ub-ua
        k,r0=divmod(e,2*lam)
        assert e==vb-va and ub+Y==vb+B and ua+Y==va+B
        assert ((ub+Y)%(2*lam)-(ua+Y)%(2*lam))%(2*lam)==r0
        for bb,ba in ((0,0),(0,4),(4,0)):
            fb,fa=x*y-bb,x*y-ba
            f=ba-bb
            assert f==fb-fa
            w=f-2*k
            assert (w+fa+bb-x*y)%2==0
            assert G-ub+va-lam*(bb+fa)==lam*f-e==lam*w-r0
            counts['terminal residue and quotient checks']+=1
    return Y,B


def vector_cases():
    for m,p in ((2,3),(4,5),(8,11)):
        assert m<p<=4*m-3 and factorial(4*m-3)%p==0
        for h in (1,m):
            for y,A,nu in product((0,1),range(3),(1,2)):
                first,last=(vector_case(m,h,2**nu,x,y,A,1) for x in (0,1))
                assert first[0]==last[0]
                if h>1:
                    assert first[1]==last[1]==0
            vector_case(m,h,2,1,1,1,0)
    for x,y,A in product((0,1),(0,1),(0,1,15)):
        vector_case(4,4,2**256,x,y,A,1)


def check_thresholds():
    for m in (2,4,8,16):
        for h in (1,m):
            K = m+h-1
            r = m if h==1 else 4*m-3
            xi,eps = F(1,2*r+1),F(1,100*r*r)
            def bar(n,i,s):
                return s-(n+1-i)*xi+n*eps
            for n,i,k in product(range(r+1),range(1,h+1),range(1,m+1)):
                strong = i+k<=n+1
                assert strong==(k<=min(m,max(0,n+1-i)))
                if n>=K:
                    assert strong
                if i>1:
                    assert (i+k<=n+2)==((i-1)+k<=n+1)
                if k>=2:
                    assert (i+k<=n+2)==(i+(k-1)<=n+1)
                for s,t in ((F(1,2),xi),(F(1),-eps)):
                    assert bar(n+1,i,s+t)==bar(n,i,s)+(t-xi+eps)
                    if i>1:
                        assert bar(n+1,i,s+t)==bar(n,i-1,s)+(t+eps)
                counts["signed order thresholds"] += 1


def check_profile_windows():
    """Test the cut and the last sector, including both horizontal endpoints."""
    B=16
    chi,rho,delta=F(1,B**12),F(1,B**10),F(1,B**50)
    origin=F(1,2)-rho
    for m in (2,4,8,16):
        for h in (1,m):
            r=m if h==1 else 4*m-3
            xi=(F(1,2)-F(1,B**4))/r
            top=F(1,2)-(m-1)*xi+3*rho
            width=top-xi
            assert F(1,16*m)<xi<top<2 and width>0
            assert origin-rho+width==1+rho-m*xi
            assert (1-2*rho)*origin>r*xi
            # Enlarge epsilon to a convenient rational upper bound.
            eps=rho/(100*(r+1))
            M=B**210
            assert F(2+2*M**2,(m*M)**60)<=eps
            for shift,base in ((-eps,0),(xi,xi),(top,xi)):
                gain=shift-base+eps
                assert gain>=(width if shift==top else 0)
            # The region for tag k in row n is cut by these two bounds.
            lower=lambda n:origin+n*eps
            ceiling=lambda n,k:1+rho-(m-k)*xi-n*eps
            length=lambda n,k:min(h,n+1-k)
            for n in range(1,r+1):
                for k in range(1,min(m,n)+1):
                    assert lower(n)-eps==lower(n-1)
                    assert length(n,k)==min(h,n+1-k)
                    assert (length(n,k)==h)==(n>=k+h-1)
                    # The shift drops the first coordinate. A factor Y
                    # requires one order less and preserves the prefix length.
                    if k<n:
                        assert length(n,k)-1<=length(n-1,k)
                        assert ceiling(n,k)+eps==ceiling(n-1,k)
                    else:
                        assert length(n,k)==1
                    if k>1:
                        assert length(n,k)==length(n-1,k-1)
                        assert 0<ceiling(n,k)-xi<ceiling(n-1,k-1)
                    # Individual terms Y^t A^j d_{a,i}. The largest admissible
                    # i is enough for the prefix bound and all earlier i follow.
                    for a in range(n):
                        for j in range(min(n-a+1,length(n,k))):
                            t=n-a-j
                            i=length(n,k)-j
                            assert i>=1 and i<=a+1-(k-t) and k-t<=a
                            assert lower(n)-(t+j)*eps==lower(a)
                            if k>t:
                                assert i<=length(a,k-t)
                                assert ceiling(n,k)-t*xi+j*eps<=ceiling(a,k-t)
                                counts['earlier tags in the prefix']+=1
                            if t:
                                remaining=ceiling(n,k)-top-(t-1)*xi+j*eps
                                assert remaining==origin-rho+(k-t)*xi-(a+t)*eps
                                assert remaining<origin-rho+a*xi
                                assert remaining<(1+rho+a*(1-2*rho)/r)*lower(a)
                                if a==0:
                                    assert remaining<origin/(1+delta)
                                counts['single large power points']+=1
                    counts['tag domains for complete prefixes']+=1
            beta=F(1,2)+2*chi
            theta_r=1/beta
            spacing=(theta_r-1-rho)/r
            assert 1-2*rho<=r*spacing<1
            assert (1+2*delta)*xi+2*eps<(F(1,2)-4*rho)/r<spacing*origin
            for n in range(1,r+1):
                theta=1+rho+n*spacing
                assert origin+n*xi<theta*origin
                for a,b in ((xi,-delta*xi),(xi,0),(eps,-eps),(-eps,eps)):
                    assert a-theta*b<spacing*origin
                    counts["right-side cut inequalities"]+=1
            for s,t in product((1-chi,1+chi),(1-beta,beta)):
                ell=s*t
                assert ell>=F(1,2)-3*chi and (theta_r*ell==s)==(t==beta)
                assert theta_r*ell<=s
            for n in range(m+h-1,r+1):
                assert n+1-h>=m
                assert F(1,2)-3*chi-(r+1)*eps>origin
                assert 1+chi+(r+1)*eps-m*xi<origin-rho+width
                counts["terminal tag regions"]+=1


def check_single_line():
    # A finite piecewise-linear mask test, including the apex and the origin.
    for d,G,k0 in product((F(1,9),F(1),F(7,4)),(F(1,3),F(2)),(0,1,4)):
        M = (2*G+k0+1)/d
        lines = [(0,0),(-2,k0),(3,k0),(M,G-M*d),(-M,G+M*d)]
        knots = sorted({F(b2-b1,m1-m2) for (m1,b1),(m2,b2) in combinations(lines,2)
                        if m1!=m2})
        for x in [knots[0]-1,*knots,*((a+b)/2 for a,b in zip(knots,knots[1:])),knots[-1]+1]:
            K = max(0,k0-2*x,k0+3*x)
            minus,plus = G+M*(x-d),max(K,G-M*(x-d))
            excess = max(0,min(minus,plus)-K)
            assert 0<=excess<=max(0,G-M*abs(x-d))
            if excess:
                assert x>d/2
            if x>=d:
                assert max(K,minus)>=G
            if x<=d:
                assert plus>=G
            if not x:
                assert minus<0 and plus==G+M*d>K
            counts["line-mask tests"] += 1


def check_one_factor():
    """Worst failure points in each branch, with rational error bounds."""
    B=16
    delta,rho,chi=F(1,B**50),F(1,B**10),F(1,B**12)
    e=F(1,2)-rho
    for m in (2,4,8,16,32):
        for h in (1,m):
            K=m+h-1
            r=m if h==1 else 2*K-1
            eps=rho/(100*(r+1))
            xi=(F(1,2)-F(1,B**4))/r
            hi=F(1,2)-(m-1)*xi+3*rho
            g=hi-xi
            def u(n,k):return e-rho+k*xi-n*eps
            assert g>0 and e/(1+delta)>u(0,0)
            weak=frozenset((a,i) for a in range(r) for i in range(1,min(h,a+1)+1))
            for a,i in weak:
                number=a+1-i
                k=min(m,number)
                # Use the actual number of steps in the coordinate,
                # even once the order of the tag has saturated at m.
                def hat(n,u,s,l):return s+n*eps-u*xi,l-n*eps
                for s,l in [(u(a,number),e+a*eps),(1+chi,e+(r+1)*eps)]:
                    X,V=hat(a,number,s,l)
                    for kind,ds,y,v in [('A',-eps,eps,0),('Y',xi,eps,1),('tag',hi,eps,1)]:
                        X1,V1=hat(a+1,number+v,s+ds,l+y)
                        X2,V2=hat(1,v,ds,y)
                        assert (X1,V1)==(X+X2,V+V2)
                        assert X2>=(g if kind=='tag' else 0) and V2<=0
                        counts['coordinate comparisons including saturation']+=1
                assert u(a,k)+g==1+rho-(m-k)*xi-a*eps
                # A z moves to the next column without a new tag.
                if i<h:
                    assert k==min(m,a+2-(i+1))
                    assert u(a,k)-eps==u(a+1,k)
                    counts['unchanged order after a move']+=1
                # Y. Test all three convolutions, including saturation.
                new=min(m,k+1)
                assert new==min(m,a+2-i)
                assert u(a,k)+xi>=u(a+1,new)
                assert u(a,k)+hi==u(a,k)+g+xi>=u(a+1,new)+g
                if new>1:assert 1<=new-1<=k
                counts['starting the tag' if not k else 'saturating the tag' if k==m else 'raising the tag']+=1
                assert e+(a+1)*eps-eps==e+a*eps
            for n in range(K,r+1):
                assert all(min(m,n+1-i)==m for i in range(1,h+1))
                for i in range(1,h+1):
                    # One extra multiplication by x has the same displacement as A.
                    number=n+1-i
                    X,V=hat(n+1,number,1+chi,F(1,2)-3*chi)
                    assert number>=m and V>e and X<e-rho+g
                    counts['terminal coordinates']+=1
                assert 1+chi+eps<u(n,m)+g
                assert F(1,2)-3*chi-eps>e+n*eps
            # The coefficient multiplying x is supported in [K,r).
            poly=[sum(comb(r,k)*comb(r-k,j-k)*(-1)**(j-k) for k in range(K,j+1))
                  for j in range(r+1)]
            E=[0]*len(poly) if h==1 else [-(1+(-1)**j)*v for j,v in enumerate(poly)]
            assert not E[r] and not any(E[:K])
            assert all(sum(comb(n,j)*poly[n] for n in range(j,r+1))==poly[j]+E[j]
                       for j in range(K,r+1))
    for p in (3,5,17,257):
        for b in (2,4,16):
            for u,v in [(F(1,b),F(2,b)),(F(1),F(7,4)),(F(b,2),F(b))]:
                for count in (16,31,64):
                    tau=F(1,count)
                    step=(v-u)*tau
                    for j in range(count):
                        t=(u+j*step)/p
                        for z in (u+j*step,u+(j+1)*step):
                            s=z/p
                            assert 1<=s/t<=1+tau
                            assert 7*t/8>=3*s/4+F(1,16*b*p)
                            counts['closed cell endpoints']+=1


def check_joint_cut():
    proof=source_text('digit-proof.tex')
    for token in (r'L_x=L_-+Y',r's=\xi',r'M_Y\geK_Y',r's_Q<\xi',
                  r'\min(L_{d_1}*K_Y*K_Y,H_{d_1}*M_Y*K_Y)'):
        assert token in proof,token
    for B,m in product((16,32,2**60),(2,5,1024)):
        rho,chi=F(1,B**10),F(1,B**12)
        for r in (m,4*m-1):
            xi=(F(1,2)-F(1,B**4))/r
            xp=F(1,2)-(m-1)*xi+3*rho
            C=F(7,8)
            assert (1-2*rho)*(F(1,2)-rho)>r*xi+3*chi
            assert F(1,B**50)*xi<chi/r
            for N,H in product((16*r,2*r*B**12,100*r*B**12),(0,F(1,8),C,4)):
                assert N*xi>=2*C
                for s in (0,xi/2,xi-chi/r,xi,(xi+xp)/2,xp,xp+chi/r,2*xp):
                    A=max(0,C+N*(s-xi))
                    Y=max(0,C-N*(s-xi))
                    low,K=max(A,min(H,Y)),max(Y,min(H,A))
                    M=max(H,C if xi<=s<=xp else 0)
                    MY=max(K,min(M,A))
                    assert low>=C or (s<xi and H<C)
                    assert K>=C or (s>xi and H<C)
                    assert MY>=C or (s>xp and H<C)
                    counts['one cut, both inherited bounds']+=1
    # Check the repeated product formula against the one-step rule.
    # Use a finite cyclic set of arguments so every infimum is a minimum.
    for n,c in product(range(2,9),(1,3,7)):
        def conv(f,g):
            return [min(f[u]+g[(v-u)%n] for u in range(n)) for v in range(n)]
        def cap(*profiles):
            return [min(c,*vals) for vals in zip(*profiles)]
        for seed in range(8):
            H=[(3*i+seed)%9 for i in range(n)]
            K=[(2*i+seed)%6 for i in range(n)]
            K[0]+=c
            M=[max(z,(5*i+2*seed)%9) for i,z in enumerate(K)]
            L={k:[(i+seed)%(10-k) for i in range(n)] for k in range(1,6)}
            power=H
            current=L.copy()
            for t in range(1,6):
                once=conv(M,power)
                nxt={1:cap(once)}
                for k in range(2,6):
                    nxt[k]=cap(once,conv(current[k-1],K))
                for k in range(1,6):
                    if k>t:
                        old=L[k-t]
                        for _ in range(t):old=conv(old,K)
                        direct=cap(once,old)
                    else:direct=cap(once)
                    assert nxt[k]==direct
                    counts['monomial profile coefficients']+=n
                power=conv(power,K)
                current=nxt


# Auxiliary polynomial comparisons. No packet from the calculation below
# is substituted into the current table of independent first pieces.
def lift(f, gamma):
    r = len(f) - 1
    return [sum(comb(b, a) * gamma**(r-b) * f[b]
                for b in range(a, r+1)) for a in range(r+1)]


def sign(a):
    return 1 - 2*(a % 2)


def basis_check():
    total = 0
    for r in range(1, 40):
        for gamma in (2, 81, 1_000_003):
            for b in range(r+1):
                lifted = lift([int(i == b) for i in range(r+1)], gamma)
                partial = 0
                for h, val in enumerate(lifted, start=1):
                    partial += sign(h-1)*val
                    if not b:
                        assert partial == gamma**r
                    elif h <= b:
                        assert partial == sign(h-1)*comb(b-1, h-1)*gamma**(r-b)
                    else:
                        assert partial == 0
                    total += 1
    return total


def poly_mul(x, y):
    out = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[i+j] += a*b
    return out


def majority_power(h, m):
    n = 4*h-3
    base = [0]*(n+1)
    for j in range(2*h-1, n+1):
        for a in range(j, n+1):
            base[a] += sign(a-j)*comb(n, j)*comb(n-j, a-j)
    p = [1]
    for _ in range(m//h):
        p = poly_mul(p, base)
    return p


def split(value, label, N=8):
    # Each chosen first piece lies within a comparison range even if all
    # further assignments are omitted when bounding this input.
    assert 0 <= label < 2*max(1, abs(value))*N
    return label, value-label


def packet(total, desired):
    # Keep the second leaf. Use each of the three actual binary sums.
    left, right = split(total, max(desired, 0))
    first, kept = split(left, max(-desired, 0))
    third, fourth = split(right, 0)
    assert kept == desired and first+kept+third+fourth == total
    return kept


def bit(q, m, h, d, A, u, gamma, rows=None):
    # Compare two bivariate polynomials in the cut variable U = L_+
    # and z. No specialization of U or divisibility assumptions are used.
    p = majority_power(h, m)
    K, r = (2*h-1)*m//h, len(p)-1
    assert K-h+1 >= m and all(a == 0 for a in p[:K])
    L = gamma*d + A
    C, S = [[u]], [[u]]
    Ch, Sh = [[u]], [[u]]
    powers = [[1]]
    out = [0]*(r+1)
    checks = 0
    for n in range(1, r+1):
        powers.append(poly_mul(powers[-1], [d, A]))
        known = [0]*(n+1)
        for i in range(n):
            product = poly_mul(powers[n-i], C[i])
            for a, x in enumerate(product):
                known[a] += comb(n, i)*x
        # On the n-th cut S_n-C_n is known coefficient by coefficient.
        cuts = [split(value, rows[n-1][a] if rows else (3*n+7*a+d) % 11)
                for a, value in enumerate(known)]
        S.append([first for first, _ in cuts])
        C.append([-second for _, second in cuts])
        Ch.append(lift(C[-1], gamma))
        Sh.append(lift(S[-1], gamma))
        for k in range(n+1):
            for a in range(n-k+1):
                # Coefficients of U^k z^a. The only exponents contributed
                # by the multiplier on the left are k and n-i-k.
                lhs = sum(comb(n, i)*comb(n-i, k)*A**(n-i-k)*Ch[i][a-n+i+k]
                          for i in range(n-k-a, n-k+1))
                rhs = sum(comb(n, i)*comb(n-i, k)*(-L)**(n-i-k)*Sh[i][a]
                          for i in range(a, n-k+1))
                assert lhs == rhs
                checks += 1
        beta = (1+sign(n))*d-1
        out[0] += p[n]*S[n][0]
        for a in range(n+1):
            out[a] += p[n]*beta*C[n][a]
    assert (out[0]-d*u) % q == 0
    if h == m:
        assert out[0] == d*u
    return out, checks


def truncated(f, q, nu, j, h):
    r = len(f)-1
    scale = q**(j-nu*r)
    assert j >= nu*r
    z = scale*sum(sign(a)*x for a, x in enumerate(lift(f, q**nu)[:h]))
    # This sum has no dependence on any input coefficient below h.
    error = sign(h-1)*sum(comb(b-1, h-1)*q**(j-nu*b)*f[b]
                          for b in range(h, r+1))
    assert z == q**j*f[0]+error
    return z, error


def polynomial_columns():
    # There is one left bit per packet. Reuse its label A across both
    # possible values of the right bit. No extra sign or constant is used.
    checks=0
    for t,J,j in ((1,1,2),(1,2,5),(2,1,31),(2,1,52),(2,1,63)):
        b=2**t
        m=b**J
        assert m<=j<m*b*b
        h=1 if 2*j<m*b*b else m
        assert (4*h-3)*(m//h)*min(h,(m-1).bit_length()**8)<=j
        nu=min(h,(m-1).bit_length()**8)
        for x in (0,1):
            for A in range(min(2**h,m*m)):
                for y in (0,1):
                    F,count=bit(2,m,h,x,A,y,2**nu)
                    checks+=count
                    assert F[0]%2==x*y and (h<m or F[0]==x*y)
                    f=[packet(z,a%5) for a,z in enumerate(F)]
                    z,E=truncated(f,2,nu,j,h)
                    assert z==E
                    f[0]=packet(F[0],1)
                    assert truncated(f,2,nu,j,h)==(z+2**j,E)
    return checks


def polynomial_example():
    F,count=bit(2,2,1,1,1,1,2,rows=[[2,1],[4,6,2]])
    assert F==[5,2,1] and lift(F,2)==[25,6,1]
    for const in (5,2,0):
        f=[]
        for a,value in enumerate(F):
            desired=value if a else const
            left,right=split(value,desired)
            pieces=split(left,desired)+split(right,0)
            assert pieces==(desired,0,0,value-desired)
            f.append(pieces[0])
        z,E=truncated(f,2,1,2,1)
        assert z==4*const+5 and E==5
        if const==2:
            assert lift(f,2)==[13,6,1]
            assert z-4!=E and z-4*f[0]==E
    return count


def polynomial_examples():
    print('Separate polynomial regressions with a truncated transform')
    print("Truncated transform on basis columns", basis_check())
    print("Comparison cut coefficients in two variables", polynomial_example()+polynomial_columns())
    checks = 0
    for q, m, h, j in [(3, 3, 1, 3), (2, 4, 4, 52), (2, 16, 4, 209)]:
        nu = min(h, (m-1).bit_length()**8)
        gamma = q**nu
        x, y, xp, u = 3, -2, -2, 1
        assert packet(x, xp) == xp and packet(y, u) == u
        # -2 is represented by the sign bit and the 2's bit in width 2.
        assert -4+0+2 == xp
        r = (4*h-3)*m//h
        F = [x*y-xp*u]+[0]*r
        for weight, d, A in [(-4, 1, 0), (1, 0, 1), (2, 1, 2)]:
            assert 0 <= A < min(gamma, m*m)
            bit_poly, count = bit(q, m, h, d, A, u, gamma)
            checks += count
            for a in range(r+1):
                F[a] += weight*bit_poly[a]
        assert (F[0]-x*y) % q == 0
        if h == m:
            assert F[0] == x*y
        f = [packet(val, (a % 11)-5) for a, val in enumerate(F)]
        z, error = truncated(f, q, nu, j, h)
        for a in range(h):
            altered = f[:]
            altered[a] = packet(F[a], f[a]+1)
            new_z, new_error = truncated(altered, q, nu, j, h)
            assert new_error == error
            assert new_z-z == (q**j if a == 0 else 0)
        print("q, m, h, j, F_0=xy, f_0=xy mod q", q, m, h, j,
              F[0] == x*y, (f[0]-x*y) % q == 0)
    print("Cut coefficients in the two variables", checks)
    # Ternary regression. The first split takes 1. Its children take 1
    # and 0. The resulting four leaves are 1,0,0,8.
    legacy,count=bit(3,3,1,1,1,1,3,rows=[[2,1],[3,4,1],[0,0,0,0]])
    assert legacy==[4,9,6,1]
    legacy[0]+=3*2-1
    assert legacy==[9,9,6,1]
    assert lift(legacy,3)==[343,120,21,1]
    assert truncated(legacy,3,1,3,1)==(343,100)
    left, right = split(9, 1)
    pieces = split(left, 1) + split(right, 0)
    assert pieces == (1, 0, 0, 8)
    f = [pieces[0], 9, 6, 1]
    z, error = truncated(f, 3, 1, 3, 1)
    assert lift(f, 3) == [127, 120, 21, 1]
    assert z == 127 and error == 100 and z % 5 == 2
    print("Polynomial example at q=3: z, error, z-q^j xy =", z, error, z-27*6)



def project(poly,gamma,h):
    """For g(Z)=Gamma^n f((1+Z)/Gamma), take (-Gamma)^a [Z^a]g."""
    g=lift(poly,gamma)
    return [(-gamma)**a*(g[a] if a<len(g) else 0) for a in range(h)]


def compare_models():
    # Polynomial multiplication supplies a separate model for the linear
    # step. The image does not contain every legal free column.
    for gamma,h in product((2,3,16),(1,2,4)):
        for x,A in product(range(2),range(3)):
            for n in range(6):
                f=[(-1)**a*(n+a+2) for a in range(n+1)]
                v=project(f,gamma,h)
                g=lift(f,gamma)
                z=poly_mul([x,A],f)
                assert lift(z,gamma)==poly_mul([gamma*x+A,A],g)
                assert project(z,gamma,h)==step(v,gamma*x+A,gamma*A)
                assert weight(v,gamma)==gamma**(h-1)*sum((-1)**a*g[a] for a in range(min(h,n+1)))
                assert all(t%gamma**i==0 for i,t in enumerate(v))
                counts['weighted multiplication identities']+=1
    assert project([2,1],2,2)==[5,-2]
    assert weight([5,-2],2)==8
    # The legal free row (0,1) at n=1, h=2 cannot be obtained this way:
    # the second projected coordinate would have to be divisible by Gamma.
    allowed=(0,1)
    assert all(0<=z<8 for z in allowed) and allowed[1]%2!=0
    # In the free-column comparison, skipping the factor Gamma=2 makes
    # the second coordinate -27 after three steps, instead of -54.
    assert action([1,0],3,3,2)==[27,-54]
    assert action([1,0],3,3,1)==[27,-27]
    print("Weighted multiplication and the distinction between projected and free columns checked.")


def scalar_shift(seq, c):
    return [sum(comb(n, k)*v*c**(n-k) for k, v in enumerate(seq[:n+1]))
            for n in range(len(seq))]


def selected_coefficients(F0,m,A,shift):
    """Expand each (T+U)^n directly and test the two degrees separately."""
    phi=[0]*len(F0)
    for n,f in enumerate(F0):
        for k in range(n+1):
            if n-k>=m and k<m:
                phi[n-k]+=f*comb(n,k)*A**k
    shifted=[sum(z*comb(n,i)*shift**(n-i) for n,z in enumerate(phi) if n>=i)
             for i in range(len(phi))]
    return phi,shifted


def scalar_case(m,d,gamma,x,y,A,s):
    """Compute the scalar table first. Truncate polynomial displacements
    independently in each monomial, including zero and the terminal degree.
    """
    r,K=m+3*d,m+d
    L=gamma*x+A
    assert len(s)==r+1 and s[0]==y and s[-1]==0
    D=scalar_shift(s,-L)
    assert scalar_shift(D,L)==s
    assert scalar_shift(D,gamma*x)==scalar_shift(s,-A)
    V=[sum(comb(n,k)*A**k*D[n-k] for k in range(min(n,d)+1))
       for n in range(r+1)]
    shifted=scalar_shift(V,gamma*x)
    losses=[val-start for val,start in zip(shifted,s)]
    # Independently evaluate every coefficient in the formal prime identity.
    # The coefficient of Y^j in S((T-L+Y)^n) collects all earlier s_a.
    for n in range(r+1):
        for j in range(n+1):
            rhs=sum(comb(n,a)*comb(n-a,j)*(-L)**(n-a-j)*s[a]
                    for a in range(n-j+1))
            assert comb(n,j)*D[n-j]==rhs
            counts['scalar formal coefficients']+=1
        tail=sum(comb(n,k)*A**k*sum(comb(n-k,a)*(-A)**(n-k-a)*s[a]
                                   for a in range(n-k+1)) for k in range(d+1,n+1))
        assert losses[n]==-tail
        if n<=d:
            assert losses[n]==0
        for low in (-1,0,1,L,L+2):
            high=L-low
            rhs=sum(comb(n,a)*(-low)**(n-a)*s[a] for a in range(n+1))
            assert rhs-sum(comb(n,a)*high**(n-a)*D[a] for a in range(n))==D[n]
            counts['scalar cuts at a common displacement']+=1

    # Integer coefficients of F and the two pieces of F(T+Gamma)-F(T).
    F0=[0]*(r+1)
    for k in range(K,r+1):
        for i in range(k,r+1):
            F0[i]+=comb(r,k)*comb(r-k,i-k)*(-1)**(i-k)*gamma**(r-i)
    change=[sum(F0[k]*comb(k,i)*gamma**(k-i) for k in range(i+1,r+1))
            for i in range(r+1)]
    lam=gamma**r
    assert change[0]==lam and change[-1]==0 and F0[r]!=0
    assert sum(abs(t)//gamma**(r-i) for i,t in enumerate(F0))<=3**r
    if d:
        assert r==2*K-1 and not any(change[1:K])
    else:
        assert all(change[i]==0 for i in range(K,r+1))
    G=sum(F0[n]*s[n]-(F0[n]+x*change[n])*V[n] for n in range(K,r+1))
    B=x*sum(change[n]*V[n] for n in range(1,K))
    Y=sum(losses[n]*F0[n] for n in range(K,r+1))
    assert Y==lam*x*y-G+B

    # Compare coefficients before substituting the row entries. The two
    # degree tests agree with k<=K-m on every homogeneous term used in F.
    phi,c=selected_coefficients(F0,m,A,gamma*x)
    _,back=selected_coefficients(F0,m,A,-A)
    assert c[0]==lam*x and c[r]==F0[r] and not any(phi[:m])
    legacy=[0]*(r+1)
    for n in range(K,r+1):
        for k in range(n+1):
            assert (n-k>=m and k<m)==(k<=K-m)
            if k<=d:
                legacy[n-k]+=(F0[n]+x*change[n])*comb(n,k)*A**k
            else:
                assert n-k<=r-K+m-1
    assert c[m:]==legacy[m:] and back[r-K+m:]==F0[r-K+m:]
    for i in range(1,m):
        assert c[i]==(x*comb(m,i)*gamma**(r-i) if K==m else 0)
    assert G==sum(f*v for f,v in zip(F0,s))-sum(c[i]*D[i] for i in range(m,r+1))
    assert B==sum(c[i]*D[i] for i in range(1,m))
    assert Y==sum((z-f)*v for z,f,v in zip(back,F0,s))
    counts['two-degree selections vs scalar sums']+=1
    counts['high coefficients matched before evaluation']+=r-m+1

    # Independent control: specialize the old free-column recurrence to
    # first entries s_a and zeros elsewhere. This identity is only algebra.
    # Its constrained choices do not supply a splitting or a price bound.
    columns=[[t]+[0]*d for t in s]
    old=mixes(columns,-L,-gamma*A)
    for n in range(r+1):
        for k,v in enumerate(old[n]):
            assert v==(comb(n,k)*(gamma*A)**k*D[n-k] if k<=n else 0)
            counts['independent free-column specializations']+=1
        assert weight(old[n],gamma)==gamma**d*V[n]
    oldY=sum(F0[n]*(weight(row,gamma)-gamma**d*s[n])
             for n,row in enumerate(mixes(columns,-A,-gamma*A)))
    oldB=x*sum(change[n]*weight(old[n],gamma) for n in range(1,K))
    oldG=sum(F0[n]*weight(columns[n],gamma)-(F0[n]+x*change[n])*weight(old[n],gamma)
             for n in range(K,r+1))
    assert (oldG,oldB,oldY)==tuple(gamma**d*t for t in (G,B,Y))
    for ua,ub in ((1,21),(21,1),(0,2*lam),(2*lam+1,1)):
        e=ub-ua
        oldE=gamma**d*e
        oldLambda=gamma**d*lam
        a,u=divmod(e,2*lam)
        c,v=divmod(oldE,2*oldLambda)
        assert a==c and v==gamma**d*u
        assert (oldE*lam)==(e*oldLambda)
        assert (ub+Y-ua-Y)%(2*lam)==u
        counts['signed terminal rescalings']+=1
    return D,V,shifted,losses,F0,change,G,B,Y


def scalar_cases():
    for m,p in ((2,3),(4,5),(8,11)):
        assert p>m and factorial(4*m-3)%p==0
        for d in (0,m-1):
            r=m+3*d
            for y,A,exponent in product(range(2),range(3),(1,2)):
                s=[y]+[(3*a+1)%13 for a in range(1,r)]+[0]
                first,second=(scalar_case(m,d,2**exponent,x,y,A,s) for x in range(2))
                assert first[3]==second[3] and first[-1]==second[-1]
                if d:
                    assert first[-2]==second[-2]==0
            scalar_case(m,d,2,1,1,1,[1]+[0]*r)
    for x,y,A in product(range(2),range(2),(0,1,15)):
        scalar_case(4,3,2**256,x,y,A,[y]+[0]*13)
    late=scalar_case(2,1,2,1,1,1,[1,0,0,3,0,0])
    D,V,shifted,losses,F0,change,G,B,Y=late
    assert D==[1,-3,9,-24,45,27]
    assert V==[1,-2,3,3,-51,252] and shifted==[1,0,-1,5,-3,-26]
    # Compare every manuscript entry to the computed sequence. Match
    # complete rows, including zero entries before the first displacement.
    text=source_text('pair-examples.tex')
    phi,c=selected_coefficients(F0,2,1,2)
    for label,row in ((r's_n',[1,0,0,3,0,0]),(r'd_n',D),
                      (r'w_n',[i+j for i,j in zip(F0,change)]),(r'c_n',c)):
        cells=label+'&'+'&'.join(str(v) for v in row)
        assert cells+r'\\' in text or cells+r'\end{array}' in text, cells
        counts['printed scalar entries']+=len(row)
    grid=source_text('pair-examples.tex')
    assert r'120TU^2' in grid and r'c_3=40+4\cdot30=160' in grid
    assert D[3]+3*3*D[2]+3*3**2*D[1]+3**3*D[0]==-24+81-81+27==3
    assert losses[3:]==[2,-3,-26]
    assert F0==[0,0,0,40,-30,6] and change==[32,0,0,0,60,0]
    assert (G,B,Y)==(18,0,14)
    assert 21+Y==35 and 1+Y==15 and 64-2*(21-1)==24
    # For the published cuts the multiplier is 64 / 32.
    assert (32*1+1,32*0-15,32*0+21,32*1-35)==(33,-15,21,-3)
    assert 2*(33-21)==2*(18-21+15)==2*(-3+15)==24
    for total,xy,lam in product((-6,0,18),range(2),(2,32)):
        for ba,bb,ua,ub in product((0,1,3),repeat=4):
            fa,fb=xy-ba,xy-bb
            va,vb=ua-(total-lam*xy),ub-(total-lam*xy)
            Ra,Sa=lam*ba+ua,lam*fa-va
            Rb,Sb=lam*bb+ub,lam*fb-vb
            assert Ra+Sa==Rb+Sb==total
            assert Ra-Rb==total-Rb-Sa==Sb-Sa==lam*(ba-bb)-(ub-ua)
            # Test the original middle formula independently of the grouping.
            assert total-ub+va-lam*(bb+fa)==Ra-Rb
            counts['combined boundary cuts']+=1
    # Mutations. Extending degree one to degree two in V(T^3) uses
    # D_1. Its coefficient is nonzero and cannot be killed by another row.
    extended=[V[n]+(comb(n,2)*D[n-2] if n>=2 else 0) for n in range(6)]
    assert extended[3]-V[3]==3*D[1]==-9
    old_term=sum((F0[n]+change[n])*V[n] for n in range(3,6))
    new_term=sum((F0[n]+change[n])*extended[n] for n in range(3,6))
    assert old_term!=new_term
    bad=sum(comb(n,n-1)*(F0[n]+change[n]) for n in range(3,6) if n-1<=2)
    assert bad==120 and bad*D[1]!=0
    assert -sum(F0[n]*losses[n] for n in range(6))!=Y
    assert scalar_case(2,1,2,1,1,0,[1,0,0,3,0,0])[-1]==0!=Y
    # A spurious x-dependent leading term changes G for x=1. The
    # correct coefficient of D_r remains the leading coefficient of F.
    contaminated=change[:-1]+[F0[-1]]
    wrong=sum(F0[n]*([1,0,0,3,0,0][n]-V[n])-contaminated[n]*V[n] for n in range(3,6))
    assert wrong+Y!=32+B and wrong!=G
    assert (G-2**5)==21-35 and (G-2**6)!=21-35
    assert (21-1)%(2*32)==20
    assert ((1-21)%(2*32))!=20
    # The analogous extra term of V(F) at a general late m would use
    # D_(m-1) exactly at n=K and k=d+1. Its normalized coefficient is
    # nonzero over Z, even when a prime divides a binomial coefficient.
    for m in (2,4,8,16):
        d=m-1
        K,r=m+d,m+3*d
        assert K-d==m and K-(d+1)==m-1
        assert comb(r,K)*comb(K,d+1)>0
        counts['cutoff counterexamples']+=1


def check_fixed_rows():
    """The two horizontal bounds move by xi. The half-plane stays fixed."""
    half, C = F(1,2), F(7,8)
    for B, m in product((16, 17, 256), (2, 4, 8, 16, 32, 2**64)):
        M = B**210
        Z = (m*M)**60
        rho, chi, delta = F(1,B**10), F(1,B**12), F(1,B**50)
        e = half-rho
        theta0, last = 1+rho, 1/(half+2*chi)
        for r in (m, 4*m-3):
            xi = (half-F(1,B**4))/r
            top = half-(m-1)*xi+3*rho
            step = (last-theta0)/r
            sigma = lambda n: e-rho+n*xi
            tag = lambda n: sigma(n-1)+top
            theta = lambda n: theta0+n*step
            # A low value outside the sector can only lie in this disk.
            disk = F(1+2*M**2,Z)
            assert disk < chi/r < xi and delta*xi < chi/r
            assert top > xi and tag(m) == 1+rho
            assert e/(1+delta) > sigma(0)
            assert r*step*e >= (1-2*rho)*e > sigma(0) > r*xi+2*chi
            assert e-chi > F(1,3) > disk
            slope = 3*C/xi
            y = lambda s: max(0, C-slope*(s-xi))
            low = lambda s: max(0, C+slope*(s-xi))
            assert y(0)>C and y(xi)==low(xi)==C
            assert y(disk)>C and y(xi+chi/r)<C and low(xi-chi/r)<C
            # Both corners of the angular interval meet the common bound.
            assert (1-chi)*(half-2*chi) > half-3*chi
            assert half-4*chi > e and 1+2*chi < tag(m)
            assert theta(r)==last and theta(r)*(half+2*chi)==1
            counts['fixed half-plane parameter sets']+=1
            rows = range(1,r+1) if r<=125 else sorted({1,m-1,m,min(r,m+1),r})
            for n in rows:
                assert sigma(n)<theta(n)*e and 0<theta(n)<2
                assert tag(n)-top==sigma(n-1)
                if n>m:
                    assert sigma(n)>sigma(m)
                # For the last comparison one local coefficient suffices.
                if m<=n<r:
                    assert 1+chi+chi/r<tag(n) and half-3*chi-chi/r>e
                earlier = range(n) if n<=125 else sorted({0,1,min(n-1,m),n-1})
                for a in earlier:
                    h=n-a
                    # The extreme failure for the low power can spend h*chi/r
                    # in either direction. Start exactly on the cut.
                    assert e-h*chi/r > F(1,3)
                    assert theta(n)*e-h*xi-theta(a)*(e+h*chi/r) >= h*(step*e-xi-2*chi/r)>0
                    assert sigma(n)-h*xi == sigma(a)
                    if a:
                        assert tag(n)-h*xi == tag(a)
                    counts['pairs of earlier and later rows']+=1
                # Advance one row including the saturated case n-1 >= m.
                old = min(m,n-1)
                requested = min(m,n)-1
                assert 0 <= requested <= old and old-requested == int(n>m)
                assert sigma(n)-xi == sigma(n-1)
                assert tag(n)-top == sigma(n-1)
                if n>1:
                    assert tag(n)-xi == tag(n-1)
                if n>m:
                    counts['saturated single steps']+=1
    assert counts['saturated single steps']
    # A separate regression for convex profiles.

    # Check the equal-division formula independently by finite minima.
    # Every discrete split costs at least h*K(total/h). Equal division
    # attains it when the common point belongs to the grid.
    K=lambda s: max(F(0), C-3*C*(s-1), s/4)
    grid=range(-4,13)
    values={0:F(0)}
    for h in range(1,7):
        updated={}
        for i,v in values.items():
            for j in grid:
                cost=v+K(F(j,4))
                updated[i+j]=min(updated.get(i+j,cost),cost)
        values=updated
        for i,v in values.items():
            exact=h*K(F(i,4*h))
            assert v>=exact and (i%h or v==exact)
            if exact<C:
                assert F(i,4)>h
            counts['convex power minima']+=1


# Retain the earlier adjusted-coordinate tests for comparison.
def scalar_regions():
    """Use n in both adjusted coordinates along the prime induction.
    The horizontal shift for a final coefficient belongs to a single
    local function of two labels, regardless of the exponent of A.
    """
    for m in (2,4,8,16,32):
        for d in (0,m-1):
            r,K=m+3*d,m+d
            B=16
            rho,chi,delta=F(1,B**10),F(1,B**12),F(1,B**50)
            xi=(F(1,2)-F(1,B**4))/r
            high=F(1,2)-(m-1)*xi+3*rho
            eps=rho/(10*r)
            assert r*eps==rho/10<(r+1)*eps
            e=F(1,2)-rho
            gap=high-xi
            cap=e-rho+gap
            assert cap==1+rho-m*xi and 0<xi<high<2
            for n in range(1,r+1):
                k=min(m,n)
                assert k==min(m,min(m,n-1)+1)
                assert 0<=k-1<=min(m,n-1)
                for a in range(n):
                    steps=n-a
                    assert max(0,k-steps)<=min(m,a)
                    assert cap+n*xi-n*eps-steps*(xi-eps)==cap+a*xi-a*eps
                    assert (e+n*eps)-steps*eps==e+a*eps
                    counts['scalar earlier rows']+=1
                if n>m:
                    assert cap+n*xi-n*eps>cap+k*xi-n*eps
                    counts['uncapped coordinates']+=1
                if n<K:
                    continue
                for t in range(d+1):
                    a=n-t
                    assert m<=a<=r
                    if a==r:
                        assert t==0 and n==r
                        assert 1+chi+a*eps-a*xi<cap
                        assert F(1,2)-3*chi-a*eps>e
                    else:
                        assert 1+chi+eps+a*eps-a*xi<cap
                        assert F(1,2)-3*chi-eps-a*eps>e
                    counts['scalar terminal rows']+=1


if __name__=='__main__':
    check_source()
    scalar_cases()
    scalar_regions()
    check_fixed_rows()
    print('Scalar rows, terminal factors and printed entries verified.')
    # Separate regressions. No inference about the free choices of one
    # model is used to certify the other.
    vector_cases()
    check_thresholds()
    check_profile_windows()
    check_single_line()
    check_one_factor()
    check_joint_cut()
    compare_models()
    polynomial_examples()
    for name,value in sorted(counts.items()):
        print(name,value,sep=' = ')
    print('OK')


from collections import Counter
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O.")
counts=Counter()
half=Q(1,2)
for B in (16,17,32,2**8,2**16+1):
    g=Q(1,B**200)
    w=Q(1,B**250)
    span=B**121
    chi=Q(1,B**12)
    rho=Q(1,B**10)
    delta=Q(1,B**50)
    eta=Q(1,B**2)
    alpha,beta=half-2*chi,half+2*chi
    last=1/beta
    assert last==Q(2,1+4*chi) and 2-last==8*chi/(1+4*chi)<rho
    assert last-1-rho>1-2*rho
    assert 12*chi<eta/8
    for c0,c1 in ((-g,g),(-g,g+span-w),(-g-span+w,g),(-g-span+w,g+span-w)):
        gap=c1-c0
        assert gap>=2*g and w/gap<=delta/2
        old=(half+chi)*(1+w/gap)
        assert old<half+3*chi/2<beta
        assert c0<c0+alpha*gap<c0+beta*gap<c1
        for cx,cy in ((c0,c1),(c1,c0)):
            lo,hi=sorted((cx+alpha*(cy-cx),cx+beta*(cy-cx)))
            assert (lo,hi)==(c0+alpha*gap,c0+beta*gap)
            # Check all corners of the old weighted means, including the
            # narrowest and widest gaps, in either orientation.
            for p,q,t in product((c0-w,c0),(c1,c1+w),(half-chi,half+chi)):
                out=p*(1-t)+q*t
                assert lo<out<hi
                counts["old extreme means"]+=1
            for s in (1-chi,1,1+chi,2,4):
                for z in (alpha-delta,alpha,1-old,half,old,half+3*chi/2,beta,beta+delta):
                    r=s*(cx+z*(cy-cx))
                    ell=(r-cx*s)/(cy-cx)
                    assert ell==z*s and (r-cy*s)/(cx-cy)==s-ell
                    assert (lo*s<=r<=hi*s)==(alpha*s<=ell<=beta*s)
                    if alpha<=z<=beta:
                        assert last*ell<=s and (last*ell==s)==(z==beta)
                        if abs(s-1)<=chi: assert ell>=half-3*chi
                        if 2<=s<=4:
                            for error in (2*delta*s,-2*delta*s):
                                sy=ell+error
                                assert abs(sy-s/2)<=12*chi<eta/8
                    counts["oriented membership tests"]+=1
        # Maximal fractional loss from h_i<5, on the full comparison strip.
        assert 2*delta < chi/4
        assert 3*chi/4+2*delta<2*chi
        for m in (2,4,1024,2**64):
            Z=(m*B**210)**60
            assert (2+Q(5,Z))*w/gap<2*delta
            assert Q(5*(1+B**330),Z)<2*delta
    for m in (2,4,1024,2**64):
        eps=Q(2+2*(B**210)**2,(m*B**210)**60)
        for n in (m,4*m-3):
            step=(last-1-rho)/n
            gain=3/step
            assert gain<=16*m and gain*(1+2*delta)<=32*m
            assert 1+rho+n*step==last
            assert (last-1)/step>n
            assert last-1==alpha/beta
            xi=(half-Q(1,B**4))/n
            origin=half-rho
            assert n*eps<=rho/10
            assert (1+2*delta)*xi+2*eps<(half-4*rho)/n<step*origin
            assert (1-chi)*alpha-n*eps>origin
            assert 1+chi+n*eps<1+rho
            for edge in (alpha,beta):
                lam=last*edge
                assert last/3<=lam<=1 and (lam==1)==(edge==beta)
                assert step/(3*lam)+(last-step)/(3*lam)==last/(3*lam)<=1
                for k in (0,n//2,n-1):
                    theta=1+rho+k*step
                    assert 1<theta<last
                    assert 0<=(last-step)/theta-lam<=2
                    assert theta*origin>origin+k*xi
                counts["two degree choices and two terminal sides"]+=1
            # Reusing the earlier cut after enlarging the interval fails
            # at the newly included upper endpoint, where d_n has no cut.
            assert beta/( (half+chi)*(1+w/(2*g)) )>1 and beta*last==1
            counts["failures prevented by synchronizing the last line"]+=1
# At the genuine last position use positive-denominator integer comparisons.
# The largest exponents have cancelled before these products are formed.
B=(2**128+2)**40
A=B**12
# alpha=(A-4)/(2A), beta=(A+4)/(2A), last=2A/(A+4).
assert 8*B**10 < A+4
assert 3*(A-4)>=2*A and A-4<A+4<2*A
assert (A-1)*(A-4) >= A*(A-6)
assert 8*A < B**50 and 96*B**2 < A
# Half-band retention at even the largest normalized width 1/(2 B^50).
assert (A+2)*(2*B**50+1) < (A+4)*(2*B**50)
counts["last-position integer endpoint checks"]+=6
for name,k in counts.items():
    print(k,name)
