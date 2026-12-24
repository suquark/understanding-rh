"""Finite sums, list minima, disjoint dilations and the cost of a mask."""
if not __debug__:
    raise SystemExit("Enable assertions")
from fractions import Fraction as F
from itertools import product
from pathlib import Path

def top(F):
    return sum(F)-min(F)

def raise_side():
    count=0
    for n in range(1,6):
        for f in product(range(-2,3),repeat=n):
            assert top(f)==max(sum(f[:j]+f[j+1:]) for j in range(n))
            for g in range(-3,4):
                h=min((g,)+f[1:])
                assert sum(f[1:])+max(f[0]-h,0)==top(f)+max(min(f)-g,0)
            for j in range(1,n):
                u=max(f[j],min(f[:j]+f[j+1:]))
                a=f[:j]+(max(f[j],f[0]),)+f[j+1:]
                assert top(a)-top(f)==max(f[0]-u,0)
            assert top(tuple(max(x,f[0]) for x in f))==sum(max(x,f[0]) for x in f[1:])
            count+=1
    return count

def mask_value(I,K,x):
    affine=[x,x+K*(x-I[0][0]),x+K*(I[-1][1]-x)]
    return min(affine+[x+K*max(a[1]-x,x-b[0]) for a,b in zip(I,I[1:])])

def union_cost():
    count=0
    for I in [[(1,2)],[(1,F(3,2)),(3,4)],[(1,2),(4,5),(7,9)],[(1,1),(3,4)]]:
        for K in (2,3,4,9,23):
            for x in [F(k,12) for k in range(-35,223)]+[r for p in I for r in p]:
                d=min(max(l-x,x-h,0) for l,h in I)
                m=mask_value(I,K,x)
                assert m==x-K*d
                assert (m>0)==any(F(K*l,K+1)<x<F(K*h,K-1) for l,h in I)
                count+=1
    return count

def scaled():
    # Check the chosen dilation of each point, including the upper endpoint.
    n=0
    for q in (2,3,5):
        C=F(2)
        for J in range(7):
            for x in [F(i,33) for i in range(-44,33*2*q+1)]+[C/q**J,C,q*C]:
                a=next((j for j in range(J+1) if q**j*x>=C),None)
                if a is None:
                    assert max(x,0)<=C/q**J
                else:
                    assert C<=x*q**a<=C*q
                    assert min(q**a*x,F(q**a,2))==q**a*min(x,F(1,2))
                n+=1
    return n
def line():
    count=0
    for q,C,d in product((2,3,5),(F(1),F(4),F(257)),(F(1,2),F(1,91))):
        h=d/(C+d)
        L=1+h
        K=(C*(1+2*h)+d)/h
        B=q*(1+2*h)
        assert K>C and d/C+2*h*(1+d/C)==3*d/C
        for u in (F(-1),F(0),F(1),L,q,q*L,B,B+h,2*B,K*L/(C+K),q*K*L/(K-C)):
            r=C*u
            head=(1+K/C)*r-K*L
            raised=(1+K/C)*r-q*K*L
            rows=min(r,(1-K/C)*r+q*K*L)
            m=min(head,rows)
            assert m==r+K*min(0,u-L,q*L-u)
            assert (raised>=r) or (r<=C*q*L and rows>=r)
            if u<=1 or u>=B: assert m+d<=0
            if L<=u<=q*L: assert m==r
            for g in (F(0),max(r,0),F(1,7)):
                paid=max(m+d-g,0)
                assert paid<=((max(r-g,0)+d) if 1<=u<=q else r+d if q<u<B else 0)
            count+=1
    return count

def fold():
    # These heights and slopes include both boundaries of each cutoff in Lean.
    n=0
    for T,e in product((1,4,257),(F(1),F(1,8),F(1,101))):
        M=F(8*T)
        k=2*M/e
        N=0
        while 2**N*e<=M:N+=1
        def rho(s,r):
            return max(abs(s),abs(r/T))/2
        def depth(s,r):
            return max(F(0),min(s+r,4-r))
        def lifted(s,r):
            return max(2**j*min(depth(s/2**j,r/2**j),max(0,r/2**j-e))
                       for j in range(N+1))
        def cutoff(s,r):
            return min(max(0,r-lifted(s,r)), k*max(0,rho(s,r)-2),k*max(0,2-max(0,r/M)))
        for s,r in product([F(-20),-2*(2+e),F(-2),F(0),F(1),F(2),F(3),F(4),2*(2+e),F(7)],
                            [-M, F(0), e/2,e,M/4,M/2,M,M*(2-e),M*(2-e/2),2*M,3*M]):
            x,y=rho(s,r),max(F(0),r/M)
            cost=max(0,r-lifted(s,r)) if 1<=y<=2 else 0
            base=max(0,r-depth(s,r)) if 1<=x<=2 else 0
            extra=e*x*(1<=x<=2)+M*x*(2<=x<=2+e)+M*y*(2-e<=y<=2)
            assert cost<=base+extra+cutoff(s,r)-cutoff(2*s,2*r)/2
            n+=1
    return n


if __name__=='__main__':
    here=Path(__file__).parent
    for f,terms in [
        ('k8masks.tex',[r'S(C)=\sum_j C_j-\min_j C_j',r'(f_0-u)_+',r'\label{eq:split-lists}',r'\pi\delta/r',r'h_i=d_i-m_i',r'Z-Z_i',r'd_i+\sum_{k\ne i} h_k']),
        ('k8probes.tex',[r'\label{eq:complete}',r'\pi C/(a q^J)',r'q^j\min(r,g(P))',
            r'h=\delta/(C+\delta)',r'Kh=C(1+2h)+\delta',r'(1+K/C)V',r'(1-K/C)V',r'3\delta/C']),
        ('k8extraction.tex',[r'v_i\alpha_j\le u_i c_i',r'u_i\beta_i<v_i\beta_j',r"n_i=u_i q_i+r'_i",r'X_{i_0}^b\prod_i',r'\sum_i\beta_i(e_i-n_i)=0']),
        ('k8increment.tex',[r'\rho(s,r)=\max(|s|,|r|/T_0)/2',r'\rho(2P)=s\in[1,q]']),
        ('k8sectors.tex',[r'\prod_j u_j(\ell,Y)^{n_j}.'])]:
        src=(here/f).read_text()
        assert all(a in src for a in terms),f
    assert all(r'H_\ell(Y)' not in (here/f).read_text() for f in ['k8masks.tex','k8sectors.tex','wiresums.tex'])
    print('Omitted minima, union profiles and scaled rays',raise_side(),union_cost(),scaled())
    print('Collinear masks and finite transfers',line(),fold())
