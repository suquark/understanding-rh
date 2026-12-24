"""Check scalar rows and the two binary ranges with one common residue modulus.

Shortened exponents exercise arithmetic and whole-word examples. The
same relative powers 28, 30 and 32 are tested on a smaller base. The
actual large parameters are checked through exact integer exponents.
Valuation examples impose extra inputs and do not prove a price
or a multiplicity theorem for arbitrary choices.
"""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
from random import Random
import re
import sys

counts = Counter()
rng = Random(20261220)


def check_source(source=None):
    # By default read the neighbouring manuscript. An explicit directory
    # permits an isolated test of a proposed replacement script.
    root=Path(__file__).resolve().parent if source is None else Path(source)
    for name,fragments in {
        'k8increment': (r'X=\piL^+',r'U=\piR^+',r'o_j\equiv\Sigma(f_{xy})\pmod2',
                        r'XU-L^-R^--b_\pi=(X-U-L^-)U+L^-(U-R^-)+(U-b_\pi)^2',
                        r'\operatorname{depth}(b_\pi)\ge2X_0(t)\ge\gamma\Phi',
                        r'\operatorname{depth}(f-b_\pi)\gev_\star\Phi',
                        r'\max(\Psi,h_x)',r'\max(d_1,h_x)',r'b_\pi-u,u,b_\pi,u',
                        r'A=(0,2/g)',r'C=(2,-2/g)',r'D=(A+C)/2',
                        r'nV_*\logQ=\BB_j',r'E/n=\frac{(2+r_i)c}{Q_{\rmrow}}+2c(g+W_*^{-2})',
                        r'2B^{742}\left(\frac{r+1}{2Q_{\rmrow}}+\frac1{H_0}\right)',
                        r'8B^{742}/H_0+4B^{-200}\le5B^{-200}<c/T_0',
                        r'nNc/(2H_*)',r'H_*=R_m^{6000}\geNH_0',r'+\frac{Nc}{2H_*}'),
        'k8layout': (r'Z_\Sigma=\sum_jz_j',r'M_\Sigma=q^N',r'D_\pm=(1,\pmH_*)',
                     r'U_j^+=(z_j-U_j^-)\bmodM_\Sigma',r'C_j=E_j-(U_j^+\bmodq^j)',
                     r'z_j-U_j^+-C_j=q^j\big(o_j-\floor{U_j^+/q^j}\big)',
                     r'A_j=\sum_{m\lei<j}(z_i-U_i^+-C_i)',
                     r'A_N\equivS-C_\Sigma\bmodq^N',
                     r'\rho_j=[A_N]_j=(\omega_j+o_j-d_j)\bmodq',
                     r'\omega_j=[A_j]_j',r'd_j=[U_j^+]_j'),
        'k8filter': (r'\Sigma(h)=\pi\sum_{\mathcalP_+}h-\sum_{\mathcalP_-}h',
                     r'z_{\rmpair}=q^jf-(q^j/\Lambda_j)e',
                     r'z_j=\Sigma(z_{\rmpair})',r'E_j=-(q^j/\Lambda_j)(\Sigma(e)\bmod2\Lambda_j)',
                     r'o_j=(z_j-E_j)/q^j',r'z_j-E_j\equivq^j\Sigma(f)\pmod{q^{j+1}}',
                     r'19-(5+1+6)=7', r'A_{i,0}=A_{i,\Sigma}-\sum_{k>0}A_{i,k}',
                     r'x_i=\sum_kL_{i,k}', r'Q^{n(D_0+2)}',r'2^nn!\cdot2^{2n(D_0+1)}',
                     r'D_0+2=2B^{371}+3\leH_0',r'Q_{\rmrow}=m^{2\cdot10^6}',
                     r'(W_k^+,W_l^+)',r'(W_l^-,W_k^-)',r'\ell(s,r)=(r-c_xs)/(c_y-c_x)',
                     r'\beta=1/2+2\chi',r'\alpha=1-\beta',r'N_F=H_0^{28}',r'mH_0\leZ=m^{60}B^{12600}\lem^{1260060}\leQ_{\rmrow}',r'xy=b_a+f_a',r'0\leb_a<2N_F',
                     r'f=b_\alpha-b_\beta=f_\beta-f_\alpha=xy-b_\beta-f_\alpha'),
        'digit-proof': (r'L_{i,k}=x_i-\sum_{a\nek}L_{i,a}',
                        r's_n=\mathcalD((T+L_x)^n)=\sum_{a=0}^n\binomnaL_x^{n-a}d_a',
                        r'\mathcalD((T+Y)^n)=\mathcalS((T-L_-)^n)',
                        r'd_n=\mathcalS((T-L_-)^n)-\sum_{a=0}^{n-1}\binomnaY^{n-a}d_a',
                        r'G=\mathcalS(F)-\sum_{a=m}^rc_ad_a',
                        r'm\lea<r',r'c_r=[T^r]F',
                        r'R_a=\Lambdab_a+u_a,',
                        r'S_a=\Lambdaf_a-v_a',
                        r'R_a+S_a=G',
                        r'\Lambdaf-e=R_\alpha-R_\beta=G-R_\beta-S_\alpha=S_\beta-S_\alpha',
                        r'\ell\leas',
                        r'\ell\geas',
                        r'2^j/\Lambda'),
        'k8sensors': (r'F_1(s)=V_*s-h_*l',r'G(s)=(v_0-h_*)s+h_*R'),
        'k8extraction': (r'Y_*+16n-1\preceqP_\kappa',),

        'ordered': (r'L_x=L_{i,k}=\Gammax+A',r'Kr\Gammar_i',
                    r'\theta_r=1/\beta',r'\Delta=\frac{\theta_r-\theta_0}{r}',r'\theta_i=\theta_0+i\Delta\quad(0\lei\ler)',
                    r'\Lambda=\Gamma^r,\\T_R=C_*^r\Gamma^{r-K+m}',
                    r'\label{eq:allocation}',r'2j<Nmm21',r'2j\geN2m-14m-3C_*^82Jt',
                    r'C_*^{r+2}\le\Gamma^{K-m}2^{u_j/16}',r'8(K-m)\ger+2',
                    r's_*=1/(32mb^3)',r'[s_*,Q_is_*]',
                    r'\label{eq:digit-convolution}',r's_0=y',r's_r=0',
                    r'd_n=\sum_{a=0}^n\binomna(-L_x)^{n-a}s_a',r's_1-d_1=L_xy',
                    r'T_n=\GammaQ_{\rmrow}(\GammaD_*)^{n-1}',r'0\les_n<2T_nN_*',
                    r'\label{eq:row-translations}',r'\mathcalD(\varphi(T))=\mathcalS(\varphi(T-L_x))',
                    r'\mathcalS(\varphi(T+U-A))=\mathcalD(\varphi(T+U+\Gammax))',
                    r'\mathcalR(U)=\mathcalS(F(T+U-A))=\mathcalD(F(T+U+\Gammax))',
                    r'c_i=\sum_{k=0}^{h-1}\binom{i+k}kw_{i+k}A^k',r'c_r=[T^r]F',
                    r'\label{eq:flat-bit}',r'F(T)=\sum_{a=K}^r\binomraT^a(\Gamma-T)^{r-a}',
                    r'n-k\geK-(m-1)=m',r'F(T)+F(\Gamma-T)=\Gamma^r',
                    r'c_0=\Lambdax',r'c_i=2x\Gamma^{r-i}b_i',
                    r'b_i=\begin{cases}\binommi/2K=m,\\0K=2m-1.\end{cases}',
                    r'F(T+\Gamma)=\Gamma^r-F(-T)',r'G=\mathcalS(F)-\sum_{i=m}^rc_id_i',
                    r'G-\Lambdaxy=u_a-v_a',r'0\leu_a<2T_RN_*',
                    r'e=u_\beta-u_\alpha=v_\beta-v_\alpha',
                    r'G-\Lambdaxy+e=u_\beta-v_\alpha',r'u_\beta,b_\beta,b_\alpha,u_\alpha',
                    ),
        'pair-examples': (
                    r'c_3=40+4\cdot30=160',r'120TU^2',
                    r'F(T)=40T^3-30T^4+6T^5',r"F(T+2)=32+40T^3+30T^4+6T^5",
                    r'G=40\cdot3-(120\cdot9-160\cdot24+60\cdot45+6\cdot27)=18',
                    r'18-32=21-35=1-15',r'e=21-1=20',r'z_{\rmpair}=64-2\cdot20=24',
                    r'z_{\rmpair}=4\cdot4-9=7',
                    r'Y_r=180-220+60-6=14=32-18',
                       r'21+14=35',r'1+14=15',r'\mathcalR(U)=F(U-1)+3[T^3]F(T+U-1)',r'-180U^2+220U^3-60U^4+6U^5',
                       r'16-4\equiv4\bmod8',r'13-7=2+4=6,\qquad4-7=-7+4\equiv5\pmod8',
                    r'\emph{Thecontributionat\(j=2\).}',r'\ref{ex:two-rows}'),
        'correction': (r'\label{eq:row-weight}',
                       r'\sum_{i=0}^rc_id_i=\mathcalS(F)+Y_r',
                       r'Y_r=-\sum_{k=h}^rt_kA^k',r't_k=[U^k]\mathcalR(U)',r's_0,\ldots,s_{r-h}',
                       r'\label{eq:delta-read}',r'Y_r=\Lambdaxy-G+B_r',
                       r'B_r=\sum_{1\lei<m}c_id_i',
                       r'|d_n|\le3N_*T_n\lew_*^n',
                       r'\le4r/D_*\leQ_{\rmrow}/D_*',
                       r'\sum_{k=0}^r|t_k|w_*^k',r'\Gamma^h|Y_r|\le(7w_*)^r',
                       r'(9w_*)^r\le\Gamma^{h-1}T_R',
                       r'\frac{2N_*T_R}{\Lambda}=\frac{2N_*C_*^r}{\Gamma^{K-m}}',
                       r'W=-2g_0D',r'g_0\Delta=3',r'p_r+Y_r=q_r+B_r',
                       r'\lambda=\theta_ra',r'\theta_r/3\le\lambda\le1',
                       r"(N-R)\cdotP'=g_0(\lambdas-\theta_i\ell)",
                       r"\bigl(N-\tfrac12(t-\lambda)W\bigr)\cdotP'=g_0t(s-\theta_k\ell)",
                       r'D=\frac{\Delta}{3\lambda}N_{r-1}+\frac{\theta_{r-1}}{3\lambda}R',
                       r'\frac{\Delta+\theta_{r-1}}{3\lambda}=\frac{\theta_r}{3\lambda}\le1',
                       r'\thref{th:digit}(i)',r'\eqref{eq:vertical-length}',
                       r'|f|<2N_F',r'|f-e/\Lambda|<2N_F+2^{u_j/16}',r'N_F=B^{140000}',
                       r'p_i=2\Gamma^{r-i}s_i',r'q_i=2\Gamma^{r-i}d_i',
                       r'B_i=x\sum_{1\lek<i}\binomikq_k',r'B_r=x\sum_{1\lei<m}b_iq_i',
                       r'Y_i=2\Gamma^{r-i}\mathcalS((T-A)^i-T^i)',
                       r'p_i+Y_i=2\Gamma^{r-i}\mathcalD((T+\Gammax)^i)=q_i+B_i+2\Lambdaxy',
                       r'\label{eq:extra-bit}',r'p_i+Y_i\equivq_i+B_i\pmod{2\Lambda}',
                       r'2n_\circ^2=2B^{742}', r'\max(1,q^{-j}|z_j|)\leB^{100002000}2^{u_j/16}'),
        'k8assembly': (
                       r"K_y=\floor{(Z_\Sigma-S')/q^w}",r"y=S\bmodq^w=Z_\Sigma-S'-q^wK_y",
                       r"K_y=\floor{S/q^w}+q^{N-w}\floor{(Z_\Sigma-S')/M_\Sigma}",
                       r"A_N\equivq^wK_y+y-C_\Sigma\bmodq^N",
                       r"A_N/q^m\equivq^aK_y+\floor{y/q^m}-\floor{C_\Sigma/q^m}\pmod{q^{N-m}}"),
    }.items():
        path=root/(name+'.tex')
        raw=path.read_text(encoding='utf-8')
        text=''.join(raw.split()).replace('&','')
        for fragment in fragments:
            assert fragment in text, (name,fragment)
        if name=='pair-examples':
            check_printed_table(raw,raw)
        counts['manuscript checks'] += 1


def mean(x, y, lam):
    return lam*x + (1-lam)*y


def check_slopes():
    # The two endpoints of the shaded interval in the fork diagram.
    for numerator, slope in ((7,F(2,3)),(6,F(1)),(5,F(4,3))):
        assert mean(-1,3,F(numerator,12)) == slope
        assert (3-slope)/4 == F(numerator,12)
    w = F(1, 256)
    ax, by = -1, 2
    A, B = [ax+i*w/4 for i in range(5)], [by+i*w/4 for i in range(5)]
    gap = B[0]-A[-1]
    for degree in range(2, 10):
        center, chi = F(1, degree), F(1, 64)
        lo = mean(A[0], B[0], center+chi)
        hi = mean(A[-1], B[-1], center-chi)
        assert hi-lo <= w+2*chi*(gap+2*w)
        for a, b, i in product(A, B, range(11)):
            assert lo <= mean(a, b, center-chi+i*chi/5) <= hi
            z = lo+(hi-lo)*i/10
            assert abs((b-z)/(b-a)-center) <= chi+w/gap
            counts['slope pairs (both implications)'] += 1


def check_mesh(q):
    # Integer degrees, including zero for the permutation. The affine
    # value adds exactly for the same slope, for either sign of r.
    chi, eta, sigma, T = F(q-1,8), F(1,256), F(1,32), 100
    slopes = [1-2*q*eta + j*eta*chi for j in range(8)]
    levels = [1-2*q*eta-eta]
    for slope in slopes:
        levels.append(levels[-1]+chi*slope)
    intercepts = [y-(1+j*chi)*v for j,(y,v) in enumerate(zip(levels, slopes))]
    for A,D0 in zip(slopes[1:-1],intercepts[1:-1]):
        def theta(i,s,r):
            return (1-sigma)*(A*s+i*D0)-sigma*r/T
        for i,j,a,b in product(range(4),range(4),range(-5,15),range(-5,15)):
            x,y=F(a,2),F(b,2)
            assert theta(i+j,x+y,b-2*a)==theta(i,x,b)+theta(j,y,-2*a)
            counts['affine tests including degree zero'] += 1
        for t in (F(i,8) for i in range(-5,35)):
            psi=max(u*t+v for u,v in zip(slopes,intercepts))
            for i,r in product((1,2,3),(-100,0,23)):
                hold=max(0,-F(r,T))
                gap=max(hold,i*psi)-theta(i,i*t,r)
                assert gap >= (1-sigma)*i*(psi-A*t-D0)+sigma*(hold+F(r,T)) >= 0
                counts['two nonnegative differences'] += 1


def hermite(K):
    a = [0]*(2*K)
    for j in range(K,2*K):
        for l in range(2*K-j):
            a[j+l] += (-1)**l*comb(2*K-1,j)*comb(2*K-1-j,l)
    return a


def check_pascal():
    for k in range(1,30):
        r=2*k-1
        a = [comb(r,n)*sum((-1)**(n-h)*comb(n,h) for h in range(k,n+1))
             for n in range(r+1)]
        assert a == hermite(k) and sum(map(abs,a)) <= 3**r
        for i in range(r+1):
            assert sum(a[n]*comb(n,i) for n in range(i,r+1)) == int(i==0)-(-1)**i*a[i]
        if k==2:
            assert a == [0,0,3,-2]
        counts['signed subset sums'] += 1


def valuation(x, p, cap):
    """Truncated p-adic valuation, including the case x=0."""
    v = 0
    while v < cap and x % p == 0:
        x //= p
        v += 1
    return v


def take(parts, total, sector):
    # The caller has only the total and the other pieces at this site.
    other = sum(x for i,x in enumerate(parts) if i != sector)
    selected = total-other
    assert selected == parts[sector]
    return selected


@lru_cache(None)
def coefficients(m,cut):
    assert cut in (0,m-1) and m>=2 and m & (m-1)==0
    K=m+cut
    r=m+3*cut
    P=[sum(comb(r,a)*comb(r-a,n-a)*(-1)**(n-a) for a in range(K,n+1))
       for n in range(r+1)]
    assert len(P)==r+1 and not any(P[:K]) and P[K] and K-cut==m
    assert sum(map(abs,P))<=3**r and sum(P)==1
    if cut:
        assert P==hermite(K)
    else:
        assert P==[0]*m+[1]
        assert all(comb(m,i)%2==0 for i in range(1,m))
    counts['two polynomial ranges']+=1
    return K,r,tuple(P)


def binary_fans(arity):
    """The lower tail at rank zero is forced. The other packets are free."""
    for total in (0, 1):
        choices = [((total-sum(u)) % 2,)+u for u in product(range(2), repeat=arity-1)]
        all_tuples = [p for p in product(range(2), repeat=arity) if sum(p) % 2 == total]
        assert sorted(choices) == all_tuples
        yield choices


def check_word_reads():
    # Retain the two- and four-share checks, and test the three-share example.
    for arity in (2, 3, 4, 9):
        zero, one = binary_fans(arity)
        assert len(zero) == len(one) == 2**(arity-1)
        if arity == 3:
            assert one == [(1,0,0), (0,0,1), (0,1,0), (1,1,1)]
    # The table lists the freely chosen bits by lane, the read by sector.
    for n,d in product(range(1,4), repeat=2):
        for values in product(range(2), repeat=n*d):
            rows = [values[i*d:(i+1)*d] for i in range(n)]
            words = tuple(zip(*rows))
            assert list(zip(*words)) == rows
            for x in product(range(2), repeat=n):
                first = tuple((x[i]-sum(rows[i])) % 2 for i in range(n))
                assert tuple(sum(col)%2 for col in zip(first,*words)) == x
                counts['word transpositions and forced first packets'] += 1

    # Stop the first packet, then split the rest in order. Compare
    # with recursively halving the remaining list after the same first cut.
    def sequential(values):
        return values[:-1]
    def history(values):
        if len(values)==1:return ()
        h=len(values)//2
        return (sum(values[:h])%q,)+history(values[:h])+history(values[h:])
    for q,l in ((2,9),(3,6),(4,5),(8,4)):
        for total in range(q):
            histories=set()
            ordered=set()
            for front in product(range(q),repeat=l-1):
                first=(total-sum(front))%q
                h=(first,)+history(front)
                assert len(h)==l-1
                histories.add(h)
                ordered.add((first,)+sequential(front))
            assert len(histories)==len(ordered)==q**(l-1)
            counts['binary split histories']+=len(histories)


# Small two-fan assignment test with g=1, step 1, two cells per side.
# The actual end points, widths and counts are checked separately.
marks = (-3,-2,-1,1,2,3)
def cells(a,b):
    return tuple(i+1 for i in range(len(marks)-1) if a<=marks[i] and marks[i+1]<=b)
left_ranks = (cells(-3,-1),)*2
right_ranks = (cells(1,3),)*2
upper_ranks = right_ranks[1]
assert left_ranks[0]==(1,2) and upper_ranks==(4,5)
omitted={0,3,6}
assert omitted.isdisjoint(set(left_ranks[0])|set(upper_ranks))
assert omitted|set(left_ranks[0])|set(upper_ranks)==set(range(7))


def check_fan_geometry():
    def neg(v):
        return tuple(-a for a in v)

    def dot(u,v):
        return sum(a*b for a,b in zip(u,v))

    def tips(v):
        a,b = (F(x,max(map(abs,v))) for x in v)
        # L=6 and R=2, as in the printed example.
        return tuple((-6*a+sign*2*b, -6*b-sign*2*a) for sign in (-1,1))

    assert set(tips((-1,2))) == {(1,-7),(5,-5)}
    cuts = [(-a,1) for a in marks]
    def descend(first,end,path):
        if first+1==end:return [path]
        mid=(first+end)//2
        normal=cuts[mid-1]
        return (descend(first,mid,path+[neg(normal)])+
                descend(mid,end,path+[normal]))
    # Both orders start with the two opposite rays of the lowest slope.
    balanced = [[neg(cuts[0])]] + descend(1,len(cuts)+1,[cuts[0]])
    assert max(map(len,balanced)) == 1+(len(cuts)-1).bit_length()
    sectors = [cuts[:j]+[neg(v)] for j,v in enumerate(cuts)] + [cuts]
    assert max(map(len,sectors)) == len(cuts)
    assert len(sectors) == len(marks)+1
    triangles = {v:tips(v) for line in cuts for v in (line,neg(line))}
    for s,r in product(range(-8,9), repeat=2):
        p = (s,r)
        support = {v:max(0,dot(a,p),dot(b,p)) for v,(a,b) in triangles.items()}
        old = 0
        holds = [max(old,*(support[v] for v in normals)) for normals in sectors]
        for i,normals in enumerate(sectors):
            if any(dot(v,p) <= 0 for v in normals):
                assert holds[i]**2 >= 4*(s*s+r*r)
        # Compare the two path orders with direct interval membership.
        direct=[r<marks[0]*s]
        direct.extend(s>0 and a*s<r<b*s for a,b in zip(marks,marks[1:]))
        direct.append(r>max(marks[0]*s,marks[-1]*s))
        assert sum(direct) <= 1
        if s<=0:
            assert not any(direct[1:-1])
            assert any(direct) == (r!=marks[0]*s)
        else:
            assert any(direct) == all(r!=a*s for a in marks)
        # At most one packet can be light. In the two selected intervals,
        # a light packet cannot be an omitted one.
        light = [i for i,value in enumerate(holds) if value**2<4*(s*s+r*r)]
        assert len(light)<=1 and all(direct[i] for i in light)
        if s>0 and s<abs(r)<3*s:
            assert omitted.isdisjoint(light)
        for family in (sectors,balanced):
            assert direct==[all(dot(v,p)>0 for v in normals) for normals in family]
        # Every boundary direction belongs to a closure, possibly two.
        overlap = sum(min(support[v],support[neg(v)]) for v in cuts)
        assert old <= min(holds) <= old+overlap
        counts['whole fan directions including boundaries'] += 1
        for ia,ib in combinations(range(len(cuts)),2):
            alpha,beta=marks[ia],marks[ib]
            # Both cuts start at the origin. Either of two differences
            # suffices in the exterior for positive horizontal coordinate.
            a,b=cuts[ia],cuts[ib]
            ua,ub=support[a],support[b]
            va,vb=support[neg(a)],support[neg(b)]
            bound=4*(s*s+r*r)
            if s>0:
                if r<=alpha*s:
                    assert min(ua,ub)**2>=bound
                    counts['lower exterior including ray']+=1
                if r>=beta*s:
                    assert min(va,vb)**2>=bound
                    counts['upper exterior including ray']+=1
                if not alpha*s<r<beta*s:
                    assert max(min(ua,ub),min(va,vb))**2>=bound
            elif max(min(ua,ub),min(va,vb))**2<bound:
                assert s<0 and beta*s<r<alpha*s
                counts['backward directions without an exterior guarantee']+=1
            if alpha*s<=r<=beta*s:
                assert min(ub,va)**2>=bound
            counts['upper and lower cuts including both axes']+=1

    for B in (16,17,31,32,2**100):
        p,w = B**371, F(1,B**250)
        d,g,span = 2*p+1,F(1,B**200),B**121
        def mark(k):
            return -g-span+k*w if k<=p else g+(k-p-1)*w
        assert (mark(0),mark(p),mark(p+1),mark(d))==(-g-span,-g,g,g+span)
        assert mark(p)-mark(p-1)==mark(p+2)-mark(p+1)==w
        assert mark(p+1)-mark(p)==2*g
        assert (1+span+g)/(2*g)<=B**330
        assert 2*(g+F(1,span**2))<=F(4,B**200)
        # At m=2 the largest B reaches the allowed m^100.
        m=2
        assert B<=m**100
        H0,Z=B**5000,(m*B**210)**60
        wall_bits=2_000_000
        assert d+2<=H0 and m*H0<=Z and Z.bit_length()<=wall_bits
        assert 8*p*p*B**200<=H0 and 10*B**120<B**200
        assert d+2 == 2*p+3 <= 3*B**371 and 2*p*p == 2*B**742
        counts['exact fan endpoint and cost checks'] += 1


def formal_square():
    # Work in F_2[Y,a,u,v]. A set lists exactly the monomials with
    # coefficient one. Equal variables in a product keep their powers.
    def mul(P,Q):
        result=set()
        for p,q in product(P,Q):
            result.symmetric_difference_update([tuple(sorted(p+q))])
        return result
    Y,a,u,v=({(i,)} for i in range(4))
    assert mul(u,u)!=u and mul(v,v)!=v
    # v is the permuted positive right column. The actual bit b is the
    # only idempotent appearing in the four-column expansion.
    for b in (set(),{()}):
        assert (mul(Y,v)^mul(a,u)^b)==(mul(v^b,v^b)^mul(v,Y^v^a)^mul(a,v^u))
    # In the output lane Y and v denote the permuted formal sums.
    o=mul(Y,v)^mul(a,u)
    assert o^mul(u,u)==mul(Y^a^u,u)^mul(Y,v^u)
    for y0,u0,w0 in product((set(),{()}),repeat=3):
        a0=y0^u0
        remainder=u0^u
        assert w0^y0==(w0^o)^(o^mul(u,u))^mul(remainder,remainder)^a0


    # The leftover part receives the final minimum. The formula for any
    # difference uses the extra part and all the other packet supports.
    for n in (1,2,3,4):
        for h in product(range(5),repeat=n):
            for d,p in product(range(5),repeat=2):
                assert max(p,min((d,*h)))==min(max(p,b) for b in (d,*h))
                restored=[max(a,min((d,*h[:i],*h[i+1:]))) for i,a in enumerate(h)]
                assert (min(restored)>=d)==(sum(a<d for a in h)<=1)
                counts['prescribed sums, including support overlaps']+=1
    # A nontrivial permutation acts on lanes. Work coefficient by
    # coefficient and keep the square of a formal variable as a square.
    left=[{(i,)} for i in range(3)]
    right=[{(3+i,),(6+i,)} for i in range(3)]
    for perm in permutations(range(3)):
        inverse_right=[right[j] for j in perm]
        for i in range(3):
            j=perm.index(i)
            value=mul(left[j],inverse_right[j])^mul(left[j]^right[i],right[i])
            assert value==mul(right[i],right[i])!=right[i]
            for bit in (set(),{()}):
                assert value^bit==mul(right[i]^bit,right[i]^bit)
                counts['permuted formal squares and actual bits']+=1


def split(value,T,N,pick):
    assert 1<=T and 1<=N and abs(value)<=T
    assert 0<=pick<2*T*N
    assert max(abs(pick),abs(value-pick))<=3*T*N
    return pick,value-pick


def three(value,T,N,labels):
    """The four site records determine the three terms of the middle formula."""
    beta,alpha=labels
    b,fb=split(value,T,N,beta)
    a,fa=split(value,T,N,alpha)
    f=a-b
    assert f==fb-fa and f+fa+b==value and abs(f)<2*T*N
    return f,fa,b


def check_fans():
    for T,N in ((1,1),(2,1),(1,2),(3,2)):
        width=2*T*N
        for v in (-T,0,T):
            seen=set()
            for b,a in product(range(width),repeat=2):
                parts=three(v,T,N,(b,a))
                assert (parts[2],parts[2]+parts[0])==(b,a)
                assert take(parts,v,0)==a-b
                seen.add(parts)
            assert len(seen)==width**2
            assert Counter(p[0] for p in seen)==Counter(
                {t:width-abs(t) for t in range(1-width,width)})
            counts['parallel pairs of choices']+=len(seen)


def check_final_cuts():
    # Use the same offset on both sides. Only the two common residues
    # enter the read at D, never either old representative at R.
    for T,N in ((1,1),(1,2),(3,2)):
        for M in (2,4,8):
            for R in range(-T,T+1):
                for ub,ua in product(range(2*T*N),repeat=2):
                    ub,nb=split(-R,T,N,ub)
                    ua,na=split(-R,T,N,ua)
                    vb,va=-nb,-na
                    e=ub-ua
                    k,z=divmod(e,2*M)
                    assert e==vb-va and abs(e)<2*T*N
                    for Y in (-3,0,2*M+1):
                        B=Y-R
                        reads=((ub+Y)%(2*M),(ua+Y)%(2*M))
                        assert reads==((vb+B)%(2*M),(va+B)%(2*M))
                        assert z==(reads[0]-reads[1])%(2*M)
                    for xy in (0,1):
                        for labels in product(range(2),repeat=2):
                            f,fa,bb=three(xy,1,1,labels)
                            o=f-2*k
                            assert (xy-o-fa-bb)%2==0
                            assert M*o-z==M*f-e==M*xy-R-ub+va-M*(fa+bb)
                    counts['independent terminal choices']+=1
    for M in (1,2,4,8,2**256):
        for q in (-2,-1,0,1,2):
            assert divmod(2*M*q-1,2*M)==(q-1,2*M-1)
            assert divmod(2*M*q,2*M)==(q,0)
            assert divmod(2*M*q+1,2*M)==(q,1)


def read_mod(left,Y,right,B,places):
    """Each side sees just its own inputs and the prefix already read."""
    prefix=0
    for i in range(places):
        base=1<<i
        a=(left//base-(prefix-Y)//base)%2
        b=(right//base-(prefix-B)//base)%2
        assert a==b
        prefix+=a*base
        assert prefix==(left+Y)%(2*base)==(right+B)%(2*base)
        counts['two-sided residue bits']+=1
    counts['congruences that are not equalities']+=left+Y!=right+B
    return prefix


@lru_cache(None)
def coefficients_at(m,cut,x):
    """Coefficient of T^k in F(T+Gamma*x), divided by Gamma^(r-k)."""
    K,r,b=coefficients(m,cut)
    bx=tuple(sum(comb(n,k)*b[n]*x**(n-k) for n in range(k,r+1)) for k in range(r+1))
    assert bx[0]==x and bx[r]==b[r]
    assert all(z%2==0 for z in bx[1:K])
    if cut==m-1:
        assert not any(bx[1:K])
        assert x==0 or all(bx[i]==(-1)**(i+1)*b[i] for i in range(1,r+1))
    else:
        assert all(bx[i]==comb(m,i)*x**(m-i) for i in range(r+1))
    return bx


class Scale:
    """Fixed row ranges, independent of bits and terminal cuts.

    In the scaled test Q_row=m^16, keeping N_*,D_*,C_* at powers
    28,30,32. For the faster sweep take N_*=8 and retain both successive
    ratios. The last fan always uses N_F=8 in the arithmetic tests.
    """
    def __init__(self,m,cut,j=None,nu=None,*,scaled=False,direct=False):
        self.m,self.cut=m,cut
        self.K,self.r,self.weights=coefficients(m,cut)
        H=m.bit_length()-1
        self.Q=1<<(1 if not cut else 2*H)
        need=2*self.r**2*self.Q
        self.wall=m**16 if scaled else 1<<(need-1).bit_length()
        self.N=self.wall**28 if scaled else 8
        self.D=self.N*self.wall**2
        self.C=self.D*self.wall**2
        assert need<=self.wall and self.D>=3*self.r*self.Q
        assert 3*self.N<self.C
        exp=self.C.bit_length()-1
        self.nu=(1 if cut==0 else 8*exp) if nu is None else nu
        self.G=1<<self.nu
        self.direct=direct
        if not direct:
            assert self.G%self.Q==0 and (cut!=0 or self.nu==1)
        self.last=self.r*self.nu
        self.M=1<<self.last  # Lambda
        self.j=self.last if j is None else j
        assert self.j>=self.last
        self.scale=1<<(self.j-self.last)
        self.TR=1<<(self.r*exp+(self.r-cut)*self.nu)
        assert self.Q==(2 if cut==0 else m*m)
        assert self.r-1+2==self.r+1<=4*m<=m**3
        assert self.TR<=(self.C*self.G)**self.r
        assert self.T(self.r)<=(self.C*self.G)**self.r
        self.terminal=2*self.TR*self.N
        self.rawScale=self.C**(m+2) if cut==0 else 1
        self.full=exp*(self.r+2)<=self.nu*cut+(self.rawScale.bit_length()-1)
        if nu is None or cut==0:
            assert self.full
        if cut==m-1 and nu is None:
            assert 8*cut>=self.r+2 and self.terminal<self.M
        self.NF=8
        self.maxF=2*self.NF-1
        self.maxE=self.terminal-1
        if self.full:
            assert self.maxE<self.C**2*self.TR<=self.M*self.rawScale
        # Shortened arithmetic experiments restrict both endpoint labels.
        self.testedE=min(self.maxE,self.M*self.rawScale-1)
        assert not self.full or self.testedE==self.maxE
        # Even e=-1 attains the largest possible nonnegative residue.
        self.errMax=2*self.M-1
        self.minO=-self.maxF-2*(self.testedE//(2*self.M))
        self.maxO=self.maxF-2*((-self.testedE)//(2*self.M))
        self.spanO=self.maxO-self.minO

    def T(self,n):
        assert 1<=n<=self.r
        return (self.wall*self.D**(n-1))<<(self.nu*n)

    def label(self,n,style,p):
        """Choose one independent first piece for each ordinary row."""
        assert 1<=n<self.r
        limit=2*self.T(n)*self.N
        if p:
            value=p**self.m*rng.randrange(1,p)
        elif style=='printed':
            value=(4 if self.cut==0 else 3)*int(n==(1 if self.cut==0 else 3))
        elif style=='zero':
            value=0
        elif style=='maximum':
            value=limit-1
        elif style=='alternating':
            value=(limit-1)*(n%2)
        else:
            value=rng.randrange(limit)
        assert 0<=value<limit
        return value


def translate(f,c):
    """Coefficients of f(T+c), low to high, by Horner multiplication."""
    p=[]
    for a in reversed(f):
        p=[u+w for u,w in zip([a]+p,[c*t for t in p]+[0])]
    return p


def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))


def shift_values(S,c):
    """Values of the linear functional on successive powers of T+c."""
    return [sum(comb(n,i)*c**(n-i)*S[i] for i in range(n+1))
            for n in range(len(S))]


def partial(D,A,cut):
    """V(T^n), retaining the powers of A through the stated order."""
    return [sum(comb(n,k)*A**k*D[n-k] for k in range(min(cut,n)+1))
            for n in range(len(D))]


def discarded(n,cut,A,at_minus_A):
    """Signed error computed only from earlier S values after shift by -A."""
    assert n-cut-1<len(at_minus_A)
    return -sum(comb(n,k)*A**k*at_minus_A[n-k] for k in range(cut+1,n+1))


def check_printed_table(raw,proof):
    block=raw.split(r'\label{ex:two-rows}',1)[1].split(r'\end{example}',1)[0]
    content=re.search(r'\\begin\{array\}\{[^}]*\}(.*?)\\end\{array\}',block,re.S)
    assert content is not None
    content=content.group(1)
    content=''.join(content.split()).replace(r'\hline','')
    all_rows=content.split(r'\\')
    names,rows=[],[]
    for line in all_rows:
        name,*values=line.split('&')
        names.append(name)
        rows.append(list(map(int,values)))
    assert names==['n','s_n','d_n',r'w_n','c_n']
    F=[0,0,0,40,-30,6]
    def valid(table):
        ns,S,D,w,c=table
        phi=[z+(i+1)*v for i,(z,v) in enumerate(zip(F,F[1:]+[0]))]
        return (ns==list(range(6)) and S==[1,0,0,3,0,0]
                and D==shift_values(S,-3)
                and w==translate(F,2)
                and c==[z+(i+1)*v for i,(z,v) in enumerate(zip(w,w[1:]+[0]))]
                and c==translate(phi,2) and dot(c,D)==dot(translate(phi,-1),S)
                and dot(F,S)-dot(c[2:],D[2:])==18)
    assert valid(rows)
    for n in rows[0]:
        for k in range(1,5):
            mutant=[r[:] for r in rows]
            mutant[k][n]+=1
            assert not valid(mutant)
            counts['printed scalar mutations detected']+=1
    # Translate first here. The constant is not used in the prime test.
    figure=proof.split(r'\art{fig:digit-grid}',1)[1].split(r'\stoppic',1)[0]
    sets=re.findall(r'\\foreach\s+\\[a-z]+/\\[a-z]+\s+in\s*\{([0-9,/ -]+)\}',figure)
    assert len(sets)==2
    top=translate(F,2)
    for fields,row,first in zip(sets,(rows[4],top),(2,3)):
        values=[tuple(map(int,term.split('/'))) for term in fields.split(',')]
        assert values==list(enumerate(row[first:],first))
    assert rows[4][1]==0 and comb(3,2)*top[3]==120
    assert rows[4][3]==top[3]+4*top[4]
    assert dot(rows[2][:4],translate([0,0,0,1],3))==rows[1][3]


def check_scalar_operators():
    # The two translations and the discarded tail are independent tests.
    for size in (2,3,5):
        for S in product((-2,-1,0,1,2),repeat=size):
            for L,A in product((-3,0,4),(0,1,3)):
                D=shift_values(S,-L)
                assert shift_values(D,L)==list(S)
                minus=shift_values(S,-A)
                for depth in range(size):
                    V=partial(D,A,depth)
                    e=[discarded(n,depth,A,minus[:n]) for n in range(size)]
                    assert shift_values(V,L-A)==[s+y for s,y in zip(S,e)]
                    assert all(err==0 for err in e[:depth+1])
                    assert depth or D==V
                    counts['scalar translation and truncation tests']+=1
    # At the boundary k=d+1 the discarded contribution need not vanish.
    S=[1,0,0,3,0,0]
    D=shift_values(S,-3)
    good=partial(D,1,1)
    for error in (partial(D,1,0),partial(D,1,2),partial(D,-1,1)):
        assert good!=error
        assert shift_values(good,2)!=shift_values(error,2)
        counts['incorrect shifts or cut orders rejected']+=1


def conditional(p,v,n,s,d,L):
    """Conditional valuation test. Here p divides L and p^m divides each first piece."""
    low=p**v.m
    Y=L-low
    assert p>v.m and L%p==0 and valuation(Y,p,v.m)>=1 and s[0]==1
    counts['single-factor prime shifts']+=valuation(Y,p,v.m)==1
    counts['extra factors at a shifted prime']+=valuation(Y,p,v.m)>1
    # D((T+Y)^n) = S((T-L_-)^n). Compare as polynomials in Y
    # before evaluating at this particular Y, using L_- = L-Y.
    for b in range(n+1):
        rhs=sum(comb(n,a)*comb(n-a,b)*(-L)**(n-a-b)*s[a]
                for a in range(n-b+1))
        assert comb(n,b)*d[n-b]==rhs
        counts['prime identity coefficients']+=1
    rhs=dot(s,translate([0]*n+[1],-low))
    terms=[comb(n,a)*Y**(n-a)*d[a] for a in range(n)]
    assert d[n]==rhs-sum(terms)
    assert rhs%low==0
    for a in range(n):
        term=d[a]
        assert valuation(term,p,v.m)>=min(v.m,a)
        for mu in range(a+1,n+1):
            term*=Y
            assert valuation(term,p,v.m)>=min(v.m,mu)
            counts['conditional order tests']+=1
            counts['counts exceeding the tag cap']+=mu>v.m
        assert term*comb(n,a)==terms[a]
    assert valuation(d[n],p,v.m)>=min(n,v.m)
    if n>=v.K:
        for k in range(v.cut+1):
            assert n-k>=v.m and d[n-k]%low==0
            counts['scalar terms with conditional multiplicity']+=1


def short_label(v,n,y,A):
    # Arithmetic only. For a shortened late multiplier the bound on e
    # needs a smaller range. Choose the last first piece that occurs
    # in Y(F) to keep its absolute value below Lambda when possible.
    # For r=4m-3 and d=m-1 this index is r-d-1. Its multiplier is
    # -[T^r]F binom(r,d+1) A^(d+1). All other first pieces are zero.
    if n!=v.r-v.cut-1 or not A:
        return 0
    seed=[y]+[0]*v.r
    at_minus_A=shift_values(seed,-A)
    base=sum(v.weights[i]*v.G**(v.r-i)*discarded(i,v.cut,A,at_minus_A)
             for i in range(v.K,v.r+1))
    step=v.weights[v.r]*comb(v.r,v.cut+1)*A**(v.cut+1)
    assert base>=0 and 0<step<v.M
    value=base//step
    assert 0<=value<2*v.T(n)*v.N
    assert 0<=base-step*value<v.M
    return value


def rows(v,x,y,A,style,p):
    L,cut,r=v.G*x+A,v.cut,v.r
    s,d=[y],[y]
    minus,delta=[y],[0]
    for n in range(1,r+1):
        # The last possible index used by this difference is n-cut-1.
        # In particular, no piece from the current row can enter it.
        delta.append(discarded(n,cut,A,minus[:max(n-cut,0)]))
        if n>cut:
            assert abs(delta[n])<=3**n*v.D**n*v.G**(n-cut-1)
        else:
            assert delta[n]==0
        terms=[comb(n,a)*(-L)**(n-a)*s[a] for a in range(n)]
        value=-sum(terms)
        if n==r:
            sn=0
        elif style=='short':
            assert cut and not v.full and not p
            sn=short_label(v,n,y,A)
        else:
            sn=v.label(n,style,p)
        T=v.T(n)
        norm=(v.G*v.D)**n
        assert 2*v.N*T<=norm==v.wall*v.N*T
        w=v.G*v.D
        assert L < 2*v.G and v.D>=v.Q
        assert all(abs(f)<=comb(n,a)*(2*v.G)**(n-a)*w**a
                   for a,f in enumerate(terms))
        ceiling=(w+2*v.G)**n
        assert abs(value)<=ceiling-norm<=4*r*v.G*w**(n-1)<=T
        dn=sn-value
        assert abs(sn)<=norm and abs(dn)<=ceiling

        if n<r:
            assert split(value,T,v.N,sn)==(sn,-dn)
            counts['nonzero first pieces of zero inputs']+=value==0 and sn!=0
            counts['ordinary scalar cuts']+=1
        else:
            assert sn==0 and dn==-value
        s.append(sn)
        d.append(dn)
        f=[0]*n+[1]
        assert dot(s,translate(f,-L))==dn
        assert dot(d,translate(f,L))==sn
        minus.append(dot(s,translate(f,-A)))
        assert abs(minus[-1])<=(v.G*v.D+v.Q)**n<=(2*v.G*v.D)**n
        if p:
            conditional(p,v,n,s,d,L)
        counts['joint transform estimates']+=1
    V=partial(d,A,cut)
    assert shift_values(V,v.G*x)==[sn+err for sn,err in zip(s,delta)]
    assert V[0]==y
    if not cut:
        assert V==d
    if style=='printed' and cut:
        assert d==[1,-3,9,-24,45,27]
        assert V==[1,-2,3,3,-51,252]
        assert shift_values(V,2)==[1,0,-1,5,-3,-26]
    return s,d,V,delta

def scaled_row(v,i,a):
    """Evaluation of the scaled monomial on S, V or the signed error."""
    assert 1<=i<v.K
    return a << (1+v.nu*(v.r-i))


def row_inputs(v,s,delta,all_rows):
    """Ordinary rows supply p_i and Y(F_i) before either terminal cut."""
    if v.cut==0 or all_rows:
        for i in range(1,v.K):
            yield i,scaled_row(v,i,s[i]),scaled_row(v,i,delta[i])


def tail(i,x,prior):
    """Independent check on unscaled short-row coefficients."""
    return sum(comb(i,k)*(2*x)**(i-k)*z for k,z in prior.items() if k<i)


def correction(v,i,x,prior):
    """B_i uses only earlier scaled residues and x."""
    if i==v.r:
        return x*sum((comb(v.m,k)//2)*z for k,z in prior.items()) if v.cut==0 else 0
    assert 1<=i<v.K
    return x*sum(comb(i,k)*z for k,z in prior.items())


def checked_read(v,x,s,d,delta,style,*,all_rows=False):
    """At R use only x and prior residues. At each N use the first pieces."""
    known={}
    exact={}
    records=list(row_inputs(v,s,delta,all_rows))
    places=v.last+1
    M=2*v.M
    assert M==1<<places
    for i,p,Y in records:
        B0=correction(v,i,x,known)%M
        changed=correction(v,i,x,{k:z+(2*k-i-1)*M for k,z in known.items()})
        assert B0==changed%M
        q=scaled_row(v,i,d[i])
        common=read_mod(p,Y,q,B0,places) if places<=128 else (p+Y)%M
        assert common==(q+B0)%M
        known[i]=(common-B0)%M
        assert known[i]==q%M
        counts['negative modular inputs']+=q<0
        B=correction(v,i,x,exact)
        assert B%M==B0 and p+Y==q+B+(2*x*s[0]<<v.nu*v.r)
        if v.cut==0:
            assert known[i]==scaled_row(v,i,d[i]%(1<<i))
            counts['short row reads']+=1
        else:
            counts['algebraic checks on late rows']+=1
        exact[i]=q
    assert list(known)==(list(range(1,v.K)) if v.cut==0 or all_rows else [])
    B0=correction(v,v.r,x,known)%M
    B=correction(v,v.r,x,exact)
    assert B%M==B0==correction(v,v.r,x,{k:z+M*k for k,z in known.items()})%M
    bx=coefficients_at(v.m,v.cut,x)
    assert B==sum((bx[k]*d[k])<<(v.nu*(v.r-k)) for k in range(1,v.K))
    Y=sum((v.weights[n]*delta[n])<<(v.nu*(v.r-n)) for n in range(v.K,v.r+1))
    if v.cut>0:
        assert B==B0==0
        if not all_rows:
            counts['terminal pairs without earlier reads']+=1
    if style=='printed':
        if v.cut==0:
            assert records==[(1,16,-4)] and known=={1:4} and (Y,B)==(-7,4)
        else:
            assert Y==14 and [delta[n] for n in (3,4,5)]==[2,-3,-26]
    return Y,B,B0


def pair(v,x,y,A,style='random',p=None):
    assert x in (0,1) and y in (0,1) and 0<=A<v.Q
    if not v.direct:
        assert (v.G*x+A)%v.Q==A
    if not v.full and style!='printed':
        style='short'
    s,d,V,delta=rows(v,x,y,A,style,p)
    bx=coefficients_at(v.m,v.cut,x)
    # Compute S(F)-V(F)-x V(E) and compare against the translated F.
    r,cut=v.r,v.cut
    F0=[w*v.G**(r-i) for i,w in enumerate(v.weights)]
    F1=translate(F0,v.G)
    Epoly=[(a-b if i>=v.K else 0) for i,(a,b) in enumerate(zip(F1,F0))]
    assert Epoly[r]==0 and not any(Epoly[:v.K])
    assert cut or not any(Epoly)
    if cut:
        assert F1==[v.M]+[(-1)**(i+1)*F0[i] for i in range(1,r+1)]
    G=dot(F0,s)-dot(F0,V)-x*dot(Epoly,V)
    assert G==dot(F0,s)-sum(bx[n]*v.G**(r-n)*V[n] for n in range(v.K,r+1))
    # Independently truncate the polynomial shift before applying D.
    trunc=[sum(comb(n,i)*A**(n-i)*F0[n] for n in range(i,min(i+cut,r)+1))
           for i in range(r+1)]
    c=translate(trunc,v.G*x)
    assert c[0]==v.M*x and c[r]==F0[r]
    assert not cut or not any(c[1:v.m])
    assert G==dot(F0,s)-dot(c[v.m:],d[v.m:])
    assert all(n-k>=v.m for n in range(v.K,r+1) for k in range(cut+1))
    # For a nonzero A, retaining one additional order introduces
    # a forbidden row at degree m-1, even though the top is unchanged.
    if cut and A:
        assert comb(v.K,cut+1)*F0[v.K]*A**(cut+1)!=0
        counts['overlong truncations exposing row m-1']+=1
    R=v.M*x*y-G
    Y,B,B0=checked_read(v,x,s,V,delta,style)
    assert B==dot(c[1:v.m],d[1:v.m])
    residual=[a-b for a,b in zip(translate(trunc,-A),F0)]
    assert not any(residual[r-cut:])
    assert residual[r-cut-1]==-F0[-1]*comb(r,cut+1)*A**(cut+1)
    assert Y==dot(residual,s) and Y-B==R and (not cut or B==0)
    upper=(9*v.D)**r*v.G**(r-cut-1)
    lower=(2*v.D)**r*v.G**(r-cut)
    assert abs(Y)<=upper and abs(B)<=lower
    assert abs(R)<=upper+lower<=(11*v.D)**r*v.G**(r-cut)<=v.TR
    assert v.TR==v.C**r*v.G**(r-cut)
    assert v.M==v.G**r and v.TR*v.G**cut==v.M*v.C**r
    if cut:
        # Purely an algebraic check with V in place of D. No optional
        # lower rows are copied in the late construction.
        assert (Y,B,B0)==checked_read(v,x,s,V,delta,style,all_rows=True)
        assert B==0 and R==Y
    else:
        assert G==-d[r] and abs(G)<=v.T(v.m)
        assert abs(R)<=v.T(v.m)+v.M<=v.TR
    if p:
        assert G%p**v.m==0
        for n in range(v.K,r+1):
            assert V[n]%p**v.m==0
        counts['conditional full differences']+=1
    if style=='printed':
        if not cut:
            assert s==[1,4,0] and d==[1,1,-15] and (G,R)==(15,-11)
        else:
            assert s==[1,0,0,3,0,0] and (G,R)==(18,14)
            assert (dot(F0,s),dot(F0,V),dot(Epoly,V))==(120,3162,-3060)
            assert trunc==[0,0,120,-80,0,6] and c==[32,0,120,160,60,6]
            assert dot(F0,d)!=dot(F0,V) and dot(Epoly,d)!=dot(Epoly,V)
    return x*y,R,G,Y,B0


def finalize(v,values,first=None,second=None,raw=False):
    """Choose ub,bb,ba,ua independently. Read each common residue at D."""
    xy,R,G,Y,B0=values
    if second is None:
        ub=rng.randrange(v.testedE+1)
    else:
        ub=second[0]
    if first is None:
        first=(rng.randrange(2*v.NF),rng.randrange(2*v.NF))
    ua=rng.randrange(v.testedE+1) if second is None else second[1]
    f,fa,bb=three(xy,1,v.NF,first)
    M=2*v.M
    def terminal(u):
        first_piece,negative=split(-R,v.TR,v.N,u)
        right=-negative
        assert first_piece+Y==right+Y-R and (right+B0)%M==(u+Y)%M
        common=read_mod(first_piece,Y,right,B0,v.last+1) if v.last<128 else (right+B0)%M
        assert common==(u+Y)%M
        counts['changed last residues']+=common!=u+Y
        counts['negative modular inputs']+=right<0
        return right,common
    vb,upper=terminal(ub)
    va,lower=terminal(ua)
    e=ub-ua
    assert e==vb-va
    e0=(upper-lower)%M
    assert e0==e%M
    z=(f<<v.j)-v.scale*e
    assert v.scale*(G-ub+va)==z+((fa+bb)<<v.j)
    assert (xy-f)%2==(fa+bb)%2
    assert abs(f)<=v.maxF and abs(e)<=v.testedE<=v.maxE and 0<=e0<=v.errMax
    assert abs(e)<v.rawScale<<v.last
    counts['extra bit needed']+=e0>=v.M
    counts['negative terminal e']+=e<0
    counts['negative terminal f']+=f<0
    if raw:
        return f,e,z,e0
    # A single positive term is a special case of a lane.
    return lane(v,(f,e,z,e0),1)


def lane(v,signed,count):
    f,e,z,res=signed
    M=2*v.M
    assert z==(f<<v.j)-v.scale*e
    error=-v.scale*(e%M)
    assert error==-v.scale*(res%M)
    o,r=divmod(z-error,1<<v.j)
    assert r==0 and -(2<<v.j)<error<=0
    assert o==f-2*(e//M) and o%2==f%2
    F,A=count*v.maxF,count*v.testedE
    assert abs(f)<=F and abs(e)<=A
    assert -F-2*(A//M)<=o<=F-2*((-A)//M)
    counts['nonzero even adjustments']+=o!=f
    counts['negative adjusted pieces']+=o<0
    return o,z,error


def binary_example():
    early=Scale(2,0,2,1,scaled=True)
    data=pair(early,1,1,1,'printed')
    for pick in (5,2,0):
        o,z,err=finalize(early,data,(0,pick),(1,0))
        assert (o,z,err)==(pick,4*pick-1,-1)
    assert three(1,1,early.NF,(0,4))==(4,-3,0)
    assert split(11,early.TR,early.N,13)==(13,-2)
    assert split(11,early.TR,early.N,4)==(4,7)
    assert finalize(early,data,(0,4),(13,4))==(2,7,-1)
    assert finalize(early,data,(0,4),(4,13))==(8,25,-7)
    assert finalize(early,data,(0,0),(13,4))==(-2,-9,-1)
    assert finalize(early,data,(0,4),(12,4))==(2,8,0)
    assert finalize(early,data,(0,4),(11,4))==(4,9,-7)
    # Knowing e only modulo Lambda would lose the parity of the change.
    assert 5%4==9%4 and divmod(5,8)!=(1,1)
    # In B_2, changing d_1 by 2 must have no effect modulo 8.
    # Omitting the even polynomial coefficient would fail this test.
    assert (2*2*2)%8==0 and (2*2)%8!=0
    # The shared correction B_2 is nonzero. Omitting it would make both reads wrong.
    first=[1,4,0]
    second=shift_values(first,-3)
    B2=4*second[1]
    Y2=discarded(2,0,1,shift_values(first,-1))
    vb,va=(u+4+second[2] for u in (13,4))
    assert (Y2,B2,vb,va)==(-7,4,2,-7)
    for u,t in ((13,vb),(4,va)):
        assert (u+Y2)%8==(t+B2)%8!=t%8
    # The printed late label is supplied directly: Gamma=2 is a
    # small arithmetic specialization, not a multiple of Q=4.
    late=Scale(2,1,6,1,direct=True)
    assert late.M==32 and late.G%late.Q!=0
    data=pair(late,1,1,1,'printed')
    assert three(1,1,late.NF,(0,1))==(1,0,0)
    assert split(-14,late.TR,late.N,21)==(21,-35)
    assert split(-14,late.TR,late.N,1)==(1,-15)
    assert finalize(late,data,(0,1),(21,1))==(1,24,-40)
    assert divmod(20,2*late.M)==(0,20) and late.scale==2
    assert ((21+data[3])%(2*late.M),(1+data[3])%(2*late.M))==(35,15)
    # Keeping the old divisor or removing the scaling factor changes z.
    assert 64-(64//(late.M*late.G))*20!=24
    assert 64-late.scale*20==24
    got=lane(late,(-1,-20,-24,-20),1)
    assert got==(1,-24,-88)
    assert (7+got[1],4*2+64*got[0],-1+got[2])==(-17,72,-89)
    print("Printed terms 4*4-9=7 and 64*1-2*20=24. Signed total -17, weighted sum 72, error -89.")


def signal(bits,G,Q,total,front):
    """Generate the integer sum and recover the digits at each missing sector."""
    assert all(bit in (0,1) for bit in bits)
    assert all(0<=a<Q for a in (total,)+front)
    assert len(bits)==1+len(front) and G%Q==0 and Q>=2 and not Q & (Q-1)
    labels=((total-sum(front))%Q,)+front
    terms=tuple(G*x+a for x,a in zip(bits,labels))
    value=sum(terms)
    assert value%Q==total
    for k,term in enumerate(terms):
        others=terms[:k]+terms[k+1:]
        assert value-sum(others)==term
        assert (total-sum(others))%Q==labels[k]
        assert divmod(term,G)==(bits[k],labels[k])
        low=[0]*len(bits)
        for j in range(Q.bit_length()-1):
            step=1<<j
            assert (total-sum(low))%step==0
            parity=((total-sum(low))//step)%2
            counts['negative carries in sector recovery']+=total<sum(low)
            digits=[a//step%2 if i!=k else 0 for i,a in enumerate(labels)]
            digits[k]=(parity-sum(digits))%2
            low=[a+step*d for a,d in zip(low,digits)]
        assert tuple(low)==labels
        counts['integer and residue recoveries at a missing sector']+=1
    return labels,value


def check_signals():
    # Lower tail, two left cells, gap, two right cells and upper tail.
    assert signal((0,1,0,0,1,1,0),4,4,3,(1,1,0,3,2,0))==((0,1,1,0,3,2,0),19)
    assert signal((1,0,1,1),4,4,3,(1,3,2))==((1,1,3,2),19)
    assert signal((0,1,1,0),4,4,1,(2,1,3))==((3,2,1,3),17)
    # Reducing the label sum prematurely destroys the integer read
    # while preserving the residue. Two independent labels at the same
    # sector could not be recovered by adding their two sums. The reversed
    # pair in the paper uses just one first bit in each selected sector.
    assert 4*3+3-(5+1+6)==3!=7 and (3-7)%4==0
    left=(1,0,1,1)
    right=(0,1,1,0)
    a,v=signal(left,4,4,3,(1,3,2))
    b,w=signal(right,4,4,1,(2,1,3))
    aa,vv=signal(left,4,4,2,(1,2,2))
    bb,ww=signal(right,4,4,2,(2,2,3))
    assert v+w==vv+ww and (v,w)!=(vv,ww)
    assert all((a[i],b[i])==(aa[i],bb[i]) for i in (0,1,3))
    assert (a[2],b[2])!=(aa[2],bb[2])
    for Q in (2,4,8):
        for G in (Q,2*Q):
            choices=set()
            for total,*front in product(range(Q),repeat=4):
                labels,value=signal((1,0,1,1),G,Q,total,tuple(front))
                choices.add(labels)
            assert len(choices)==Q**4
    for m in (2,4,32,2**50):
        v0,h=32*m,m**10
        pos,neg=v0+h,v0-h
        assert neg<0<pos and pos-neg==2*h
        assert 2*h-abs(neg)==pos<=2*m**10<m**60
        if m>=32:
            assert F(4*v0*v0*m**5,h)==F(4096,m**3)<1
        for s in (-3,-1,0,1,3):
            # For a selected packet the exceptional sector requires s>0.
            available = 0 if s>0 else m**60*abs(s)
            assert available >= neg*s
            counts['negative site inclusion tests']+=1

def binary_lanes(v):
    """Two successive word reads, one sum per lane and both lists of products."""
    Q,j = v.Q,v.j
    pi = (2,0,1)
    n = len(pi)
    inverse = tuple(pi.index(i) for i in range(n))
    Y=(1,0,1)
    def fan(total):
        front=tuple(rng.randrange(2) for _ in range(len(marks)))
        return ((total-sum(front))%2,)+front
    packets={(1,t):fan(Y[inverse[t]]) for t in range(n)}
    u=tuple(sum(packets[1,t][i] for i in upper_ranks)%2 for t in range(n))
    lower=tuple((Y[inverse[t]]-u[t])%2 for t in range(n))
    for t in range(n):
        packets[0,t]=fan((Y[t]+u[pi[t]])%2)
        assert sum(packets[0,t])%2==lower[pi[t]]
    labels,sums,first={},{},{}
    d=len(marks)+1
    for t in range(n):
        total=rng.randrange(Q)
        front=tuple(rng.randrange(Q) for _ in range(d-1))
        first[t]=tuple(packets[0,t][i] if i in left_ranks[0] else
                       packets[1,t][i] if i in upper_ranks else 0 for i in range(d))
        assert all(not first[t][i] for i in omitted)
        labels[t],sums[t]=signal(first[t],v.G,Q,total,front)
    assert len(sums)==n and sum(map(len,labels.values()))==n*d
    used=Counter()
    def branch(b,t):
        xs=packets[b,t]
        terms=[]
        for k,l in product(left_ranks[b],right_ranks[b]):
            i,partner=(k,l) if b==0 else (l,k)
            x,y,A=xs[i],xs[partner],labels[t][i]
            assert first[t][i]==x and x*y==xs[k]*xs[l]
            used[t,i]+=1
            others=sum(v.G*first[t][a]+labels[t][a] for a in range(d) if a!=i)
            assert sums[t]-others==v.G*x+A
            assert (sums[t]%Q-others)%Q==A
            data = pair(v,x,y,A)
            f0,e,z,e0 = finalize(v,data,raw=True)
            assert data[0]==x*y
            counts['retained bits different from xy']+=f0%2!=x*y
            terms.append((f0,e,z,e0))
            counts['binary selected products']+=1
        return tuple(map(sum,zip(*terms)))

    positive=[branch(0,t) for t in range(n)]
    negative=[branch(1,t) for t in range(n)]
    assert used=={(t,i):len(upper_ranks) if i in left_ranks[0] else len(left_ranks[1])
                  for t in range(n) for i in left_ranks[0]+upper_ranks}
    counts['binary labels shared across partners']+=len(used)
    pairs=len(left_ranks[0])*len(right_ranks[0])
    out=[]
    for t in range(n):
        assert (Y[inverse[t]]*u[t]-lower[t]*u[t])%2==u[t]
        signed=tuple(a-b for a,b in zip(positive[inverse[t]],negative[t]))
        out.append(lane(v,signed,2*pairs))
    return out,v.errMax*v.scale


def check_complete_word():
    """All positions of one small arithmetic word, with the same b and J.

    For m=b=8 use a shortened late exponent 6 with A=0 or 1.
    At shortened late positions use the indicated subset of choices.
    Use one selected pair in each branch and reuse row choices. The two branches of one lane share a single sum.
    No large-scale price or small-error inequality is assumed here.
    """
    b=m=8
    N=m*b**2
    pi=(2,0,1)
    inv=tuple(pi.index(i) for i in range(3))
    Y,u=(1,0,1),(1,1,0)
    lower=tuple((Y[inv[t]]-u[t])%2 for t in range(3))
    sampled={}
    tables={}
    max_abs_error=0
    for j in range(m,N):
        cut=0 if 2*j<N else m-1
        v=Scale(m,cut,j,1 if cut==0 else 6)
        left,right=left_ranks[0][0],upper_ranks[0]
        width=len(marks)+1
        def bits(a,b):
            return tuple(a if i==left else b if i==right else 0 for i in range(width))
        shared={}
        for t in range(3):
            first=bits(Y[t],u[t])
            front=tuple(int(t!=0) if i in (left,right) else (i+j+t)%v.Q for i in range(1,width))
            shared[t]=(first,*signal(first,v.G,v.Q,(j+t)%v.Q,front))
        def term(sign,t):
            packets=bits(Y[t],u[pi[t]]) if sign==1 else bits(lower[t],u[t])
            if sign==-1:
                assert sum(packets)%2==Y[inv[t]] and sum(packets[i] for i in upper_ranks)%2==u[t]
                rank,partner=right,left
            else:
                assert sum(packets)%2==(Y[t]+u[pi[t]])%2
                rank,partner=left,right
            first,labels,integer=shared[t]
            x,y,A=packets[rank],packets[partner],labels[rank]
            assert integer-sum(a+v.G*first[i] for i,a in enumerate(labels) if i!=rank)==v.G*x+A
            key=(cut,x,y,A)
            if key not in sampled:
                sampled[key]=pair(v,x,y,A)
            return finalize(v,sampled[key],raw=True)
        plus=[term(1,t) for t in range(3)]
        minus=[term(-1,t) for t in range(3)]
        rows=[]
        for t in range(3):
            signed=tuple(a-b for a,b in zip(plus[inv[t]],minus[t]))
            rows.append(lane(v,signed,2))
        tables[j]=rows,v.scale*v.errMax
        # Witness for the exact outer height, with independent first pieces.
        data=sampled[(cut,Y[0],u[pi[0]],0)]
        _,_,err=finalize(v,data,(0,0),(0,1))
        max_abs_error-=err
        counts['complete word early' if cut==0 else 'complete word late']+=1
    assert len(tables)==N-m==504
    assert max_abs_error==sum(bound for _,bound in tables.values())
    check_assembly(tables,m)


def check_outer_heights():
    # A difference of one-pair coefficient ranges can miss the new endpoint.
    v=Scale(2,0,2,1)
    F,A=v.maxF,v.testedE
    assert F==15 and A%(2*v.M)==7
    o,_,_=lane(v,(2*F,-2*A,8*F+2*A,-2*A),2)
    assert o==v.spanO+2
    # Both signs occur. One active e suffices for the largest absolute error,
    # independently of the remaining number of labels.
    for k in (1,2,3):
        for n in range(1,5):
            for pi in permutations(range(n)):
                for a,b in product((0,1),repeat=2):
                    first=three(1,1,1,(1-a,a))[0]
                    other=three(1,1,1,(a,1-a))[0]
                    assert first==-other==2*a-1
                    for active in range(n):
                        ep=[-b*int(i==active) for i in range(n)]
                        en=[(1-b)*int(i==pi[active]) for i in range(n)]
                        for dest in range(n):
                            i=pi.index(dest)
                            e=ep[i]-en[dest]
                            z=128*k*(first-other)-4*e
                            r=((ep[i]%64)-(en[dest]%64))%64
                            assert r==e%64==63*int(i==active)
                            assert z+4*r==128*(k*(first-other)-2*(e//64))
                            counts['extreme labels after permutation']+=1
    for shifts in ((0,),(0,1,2,0,1),(0,1,2,3,1,2,3,4)):
        possible={0}
        maximum=0
        for j,d in enumerate(shifts):
            k=1+j%2
            branch={sum(t) for t in product(range(8),repeat=k)}
            local={-((u-v)%8) for u,v in product(branch,repeat=2)}
            assert max(local)==0 and min(local)==-7
            possible={x+2**d*y for x,y in product(possible,local)}
            maximum+=2**d*7
            assert (max(possible),min(possible))==(0,-maximum)
            counts['simultaneous error maxima']+=1


def check_assembly(tables,m):
    # Use exactly the N-bit alphabet, even when the signed sum exceeds it.
    w=m+3
    N=max(tables)+1
    assert m<w<N
    M=2**N
    for lane in range(3):
        entries={j:rows[lane] for j,(rows,_) in tables.items()}
        Z=sum(z for _,z,_ in entries.values())
        assert Z==sum(2**j*o+err for j,(o,_,err) in entries.items())
        for seed in (0,1,M//3,M//2,M-1):
            A=V=prefix=low=0
            for j,(o,z,E) in sorted(entries.items()):
                h=2**j
                assert z==h*o+E and prefix==A%h
                # Missing positions of the sparse sample are zero.
                u=(seed*(2*j+1))%M
                v=(z-u)%M
                r=v%h
                d=(v//h)%2
                assert (u+r-E)%h==0
                low+=(E-r)%h
                omega=(A//h)%2
                rho=(o+omega-d)%2
                A+=u
                V+=v
                new=A%(2*h)
                rhs=(new-E+r)%(2*h)
                assert divmod(rhs,h)==(rho,prefix)
                prefix=(prefix+h*rho+E-r)%(2*h)
                assert prefix==new and (rho-omega+d)%2==o%2
                counts['reversible one-bit updates on the computed tables']+=1
            S=A%M
            V%=M
            K,y=divmod(Z-V,2**w)
            assert S==prefix==(Z-V)%M and y==S%2**w
            assert K==S//2**w+2**(N-w)*((Z-V)//M)
            assert low%2**m==y%2**m
            paid=(y//2**m)%2**(w-m)
            assert S==(K*2**w+paid*2**m+low%2**m)%M
            counts['assembled lane outputs']+=1



def check_lines():
    """The two bases contain endpoints of the same line, in both slope orders."""
    def sub(a,b):
        return tuple(x-y for x,y in zip(a,b))
    def scale(t,a):
        return tuple(t*x for x in a)
    def xy(p,n):
        d=sum(x*x for x in n)
        return ((p[0]*n[0]+p[1]*n[1])/d,(-p[0]*n[1]+p[1]*n[0])/d)
    def line(x,y,v):
        norm=max(map(abs,v))
        assert norm>0
        n=scale(F(1,norm),v)
        # Only the ordering of L, Z and the coordinates is needed.
        z=F(1)+sum(map(abs,x))+sum(map(abs,y))
        L=(2*z)**14
        a,b=xy(x,n)
        c,d=xy(y,n)
        assert a*a+b*b < z*z and c*c+d*d < z*z
        assert -L<c<=a<L and b==d and abs(b)<2*z
        # Endpoint interpolation weights on the bases at plus and minus L.
        assert 0<(b+2*z)/(4*z)<1
        if x!=y:
            assert a>c and sub(x,y)==scale(a-c,n)
        counts['collinear base points']+=1
    D=(F(1),F(0))
    for m,cut in ((2,0),(4,0),(2,1),(4,3)):
        r=coefficients(m,cut)[1]
        beta=F(1,2)+F(2,4**12)
        first=1+F(1,4**10)
        last=1/beta
        delta=(last-first)/r
        g=3/delta
        W=scale(-2*g,D)
        for cx,cy in [(F(-1),F(2)), (F(2),F(-1)),(F(-7,3), F(5,3)),(F(5,3),F(-7,3))]:
            ell=(-cx/(cy-cx),1/(cy-cx))
            R=scale(3,ell)
            P=scale(32*m+m**10,D)
            line(P,P,(cx,-1))
            for i in range(1,r+1):
                theta=first+i*delta
                for lam in ((F(1),last-1) if i==r else (F(1),)):
                    N=scale(g,sub(scale(lam,D),scale(theta-delta,ell)))
                    v=sub(scale(lam,D),scale(theta,ell))
                    assert sub(N,R)==scale(g,v)
                    line(N,R,v)
                    for k in range(1,i):
                        prev=first+k*delta
                        t=(theta-delta)/prev
                        assert 0 <= (t-lam)/2 <= 1
                        A=scale((t-lam)/2,W)
                        w=sub(D,scale(prev,ell))
                        assert sub(N,A)==scale(g*t,w)
                        line(N,A,w)
    # Split the remaining sum in the order of the cuts. Include the final label.
    for Q in (2,4,8):
        for seq in product(range(Q),repeat=4):
            total=sum(seq)%Q
            for k in range(len(seq)-1):
                later=sum(seq[k+1:])%Q
                assert (total-later)%Q==seq[k]
                total=later
            assert total==seq[-1]
            counts['successive readings of a sum']+=1


def check_read_geometry():
    """Follow both terminal lines, keeping the same R and the same earlier rows."""
    for m,cut in ((2,0),(4,0),(2,1),(4,3)):
        r=coefficients(m,cut)[1]
        B=4
        chi,rho,width=F(1,B**12),F(1,B**10),F(1,B**250)
        a,b=F(-1),F(2)
        gap=b-a
        beta=F(1,2)+2*chi
        alpha=1-beta
        lo,hi=a+alpha*gap,a+beta*gap
        assert a<lo<hi<b
        assert lo<mean(a-width,b,F(1,2)+chi)<mean(a,b+width,F(1,2)-chi)<hi
        last=1/beta
        delta=(last-1-rho)/r
        th=[1+rho+i*delta for i in range(r+1)]
        assert th[r]==last and 2-rho<=last<2 and 1-2*rho<=r*delta
        g=3/delta
        assert g<=16*m
        lam_a=last*alpha
        assert lam_a==last-1 and last/3<=lam_a<=1
        for site in (alpha,beta):
            lam=last*site
            uN=delta/(3*lam)
            uR=th[r-1]/(3*lam)
            assert min(uN,uR)>0 and uN+uR==last/(3*lam)<=1
            for s in (F(-2),F(0),F(1),F(3,2)):
                for rp in (a*s,lo*s,(lo+hi)*s/2,hi*s,b*s,F(-1),F(1)):
                    for cx,cy in ((a,b),(b,a)):
                        ell=(rp-cx*s)/(cy-cx)
                        assert (rp-cy*s)/(cx-cy)==s-ell
                        if s>0:
                            assert (alpha*s<=ell<=beta*s)==(lo*s<=rp<=hi*s)
                        R=3*ell
                        N=g*(lam*s-th[r-1]*ell)
                        assert N-R==g*last*(site*s-ell)
                        assert (N>=R)==(ell<=site*s)
                        assert (N<=R)==(ell>=site*s)
                        assert uN*N+uR*R==s<=max(0,N,R)
                        counts['terminal boundaries in both orders']+=1
            for ell in (F(0), -width/gap):
                assert 3*ell<=0 and g*(lam-th[r-1]*ell)<=32*m
        for n in range(1,r+1):
            assert th[n]-th[n-1]==delta
            for lam in ((F(1),lam_a,last/3) if n==r else (F(1),)):
                for ell in (F(-3,2),F(-1,7),F(0),F(2,5),F(3)):
                    points={F(-2),F(0),F(1)}
                    for i in (0,n-1,n):
                        cut=th[i]*ell/lam
                        points.update([cut,cut-delta/5,cut+delta/5])
                    for s in points:
                        N=g*(lam*s-th[n-1]*ell)
                        R,W=3*ell,-2*g*s
                        G1,Psi=max(0,N),max(0,R)
                        assert N-R==g*(lam*s-th[n]*ell)
                        if lam*s>=th[n]*ell:
                            assert G1>=Psi
                        if lam*s<=th[n]*ell:
                            assert G1<=Psi
                        # All ordinary first pieces still use coefficient 1.
                        for i in range(n):
                            ratio=th[n-1]/th[i]
                            assert 1<=ratio<2 and 0<=ratio-lam<=2
                            old=g*(s-th[i]*ell)
                            assert ratio*old+(ratio-lam)*W/2==N
                            if s<th[i]*ell:
                                assert G1<=max(0,W)
                                if G1>0:
                                    assert ell<0 and W>0
                                    counts['negative horizontal site needed']+=1
                            else:
                                assert G1<=max(0,2*old)+max(0,W)
                            counts['earlier-row convex hulls']+=1
                        counts['two-sided support tests']+=1


def check_exact_ranges():
    # Endpoint tests with the same relative powers on a smaller base.
    for m,cut in ((2,0),(2,1),(4,0),(4,3)):
        v=Scale(m,cut,scaled=True)
        H=m.bit_length()-1
        assert v.wall==m**16 and v.N==v.wall**28
        assert v.D==v.wall**30 and v.C==v.wall**32
        assert v.nu==(1 if cut==0 else 8*32*16*H)
        if cut and m>=4:
            assert v.T(v.r-1)>v.TR
            counts['ordinary cut larger than terminal bound']+=1
        for x,y,A,style in ((0,0,0,'maximum'),(1,1,v.Q-1,'alternating'),
                            (1,0,1,'random'),(0,1,0,'zero')):
            data=pair(v,x,y,A,style)
            for upper,lower in product((False,True),repeat=2):
                f=v.maxF if upper else -v.maxF
                e=v.maxE if lower else -v.maxE
                first=(0,f) if upper else (-f,0)
                second=(e,0) if lower else (0,-e)
                k,e0=divmod(e,2*v.M)
                assert finalize(v,data,first,second)==(f-2*k,(f<<v.j)-v.scale*e,-v.scale*e0)
                counts['fixed-scale endpoint tests']+=1
    for H in (20_000_000,20_000_001,10**10):
        # Exact binary exponents of the paper parameters.
        wall=2_000_000*H
        logN,logD,logC=28*wall,30*wall,32*wall
        nu=8*logC
        assert 60*H+12600*(100*H)==1_260_060*H<=wall
        assert 6+4*H<=wall and logD-logN==logC-logD==2*wall
        assert 2*H<=nu==512_000_000*H<2**29*H
        assert 2+nu+38_003*H<2**35*H
        # The two scales remain separate even for B independent of m.
        for logB in (40*128, 100*H):
            assert H+5000*logB <= 60*H+12600*logB <= wall
            assert 2+371*logB <= 5000*logB
            assert 3+(742+200)*logB <= 5000*logB
        assert 2+28*5000<=100_000_000
        assert 2**64>16*80*100_002_000
        counts['large parameter exponent checks']+=1


def check_tables():
    # One table for every position of a small word, plus full fans on
    # representative positions. The short exponents are for arithmetic.
    check_complete_word()
    tables={}
    for m,j,cut,nu in ((2,2,0,1),(4,31,0,1),(8,255,0,1),(8,256,7,6)):
        v=Scale(m,cut,j,nu)
        assert (cut==m-1)==(2*j>=m**3)
        entry=binary_lanes(v)
        if m==8:
            tables[j]=entry
    check_assembly(tables,8)
    full=Scale(4,3)
    assert full.G==full.C**8 and full.rawScale==1
    binary_lanes(full)
    # Every auxiliary label is tested in a shortened arithmetic table.
    for A,x,y in product(range(16),range(2),range(2)):
        v=Scale(4,3,64,4)
        data=pair(v,x,y,A,style="short")
        assert data[0]==x*y and (data[3]-data[1])%(2*v.M)==data[4]
        counts["shortened late labels at both bits"]+=1
    # Hold the ordinary first pieces fixed and change x. The final
    # correction is independent of x for the long rows only.
    for m,cut in ((2,0),(4,0),(8,0),(16,0),(2,1),(4,3)):
        v=Scale(m,cut)
        for A,y,style in product((0,v.Q-1),(0,1),('zero','maximum')):
            a,b=(pair(v,x,y,A,style) for x in (0,1))
            if cut:
                assert a[1]==b[1] and b[2]-a[2]==v.M*y
                assert a[0]==0 and b[0]==y
            for data in (a,b):
                finalize(v,data)
    # Perturb any previous representative by exactly its current modulus.
    # A frozen snapshot is sufficient even for simultaneous bit updates.
    for r in (2,4,8,16,32,64):
        for i in range(1,r+1):
            places=i+int(i==r)
            for k in range(1,i):
                step=comb(i,k)<<(i-k)
                assert (step<<k)%(1<<places)==0
                for j in range(places):
                    assert (step<<min(j,k))%(2<<j)==0
                    counts['lower bits suffice']+=1
    # If r=3, x=1 and d_1 changes by 2, B_3 changes modulo 16.
    assert tail(3,1,{1:2})%16==8
    # For r=2 the low bit really matters even though B_2 vanishes modulo 4.
    assert tail(2,1,{1:1})%8==4
    # Conditional numerical valuation tests. All discarded pieces in
    # this example are multiples of p^m. Perturb e alone to lose the tag.
    for m,cut,p in ((2,0,3),(2,1,3),(2,1,19),(4,3,5)):
        v=Scale(m,cut)
        A=(-v.G)%p
        assert A<v.Q and (v.G+A)%p==0
        data=pair(v,1,1,A,p=p)
        bb,ba=0,data[0]
        ub,ua=p**m,(-data[1])%p**m
        assert data[2]%p**m==ub%p**m==(ua+data[1])%p**m==0
        _,z,_=finalize(v,data,(bb,ba),(ub,ua))
        assert z%p**m==0
        _,changed,_=finalize(v,data,(bb,ba),(ub,ua+1))
        assert changed%p!=0
    for places in (2,3,8,100,2050):
        for a,Y,B in ((1,-4,3),(0,0,-2),(14,3,-2),(-9,-3,17)):
            read_mod(a,Y,a+Y-B+(1<<places),B,places)
    for key in ('negative adjusted pieces','nonzero even adjustments','negative carries in sector recovery','retained bits different from xy',
                'single-factor prime shifts','extra factors at a shifted prime',
                'ordinary cut larger than terminal bound','incorrect shifts or cut orders rejected',
                'congruences that are not equalities','nonzero first pieces of zero inputs',
                'negative modular inputs','extra bit needed','overlong truncations exposing row m-1',
                'counts exceeding the tag cap','negative horizontal site needed',
                'changed last residues','short row reads',
                'terminal pairs without earlier reads','algebraic checks on late rows','lower bits suffice',
                'negative terminal e','negative terminal f','lower exterior including ray',
                'upper exterior including ray','backward directions without an exterior guarantee'):
        assert counts[key]>0,key


if __name__=='__main__':
    check_source(sys.argv[1] if len(sys.argv)>1 else None)
    check_pascal()
    check_slopes()
    check_mesh(2)
    check_mesh(3)
    check_word_reads()
    check_signals()
    check_fan_geometry()
    formal_square()
    check_fans()
    check_final_cuts()
    check_scalar_operators()
    check_outer_heights()
    check_read_geometry()
    check_lines()
    binary_example()
    check_exact_ranges()
    check_tables()
    for name,value in sorted(counts.items()):
        print(name,value,sep=' = ')
    print('OK')
