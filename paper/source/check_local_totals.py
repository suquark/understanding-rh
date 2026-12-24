"""Compare the two index maps with direct reduction in an integer ring."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache as cache
from itertools import product
from math import comb
from pathlib import Path

if not __debug__:
    raise SystemExit('Run with assertions enabled')

@cache(None)
def signed(p,j):
    return (-1)**(p*j)

@cache(None)
def inverse(p,j):
    if not j:return 1
    return -sum(comb(p*j,p*i)*inverse(p,i)*signed(p,j-i) for i in range(j))

@cache(None)
def C(p,n,z,a,b):
    # Independent of the shift formula. Multiply by z-A-B once per step.
    coeff={(0,0):1}
    for _ in range(n):
        w=Counter()
        for (i,j),v in coeff.items():
            w[i,j]+=z*v
            w[(i+1)%p,j]-=(a if i==p-1 else 1)*v
            w[i,(j+1)%p]-=(b if j==p-1 else 1)*v
        coeff=w
    return coeff[0,0]

def J(p,n,r,z,a,b):
    return 0 if r>n else (-1)**r*comb(n,r)*C(p,n-r,z,a,b)

# Site 0 sees n but not r. Site 1 sees r and the box bound D but not n.
@cache(None)
def edges(p,D,i,local_degree,k,back):
    ans=[]
    for j in range((D if i else local_degree)//p+1):
        d=local_degree+(1 if i else -1)*p*j
        assert 0<=d<=2*D and 0<=k+j<=2*D
        u=(inverse if back else signed)(p,j)
        m=u*comb(d if i else local_degree,p*j)
        ans.append((d,k+j,m*(-1)**(i*p*j)))
    return tuple(ans)

def entry(p,n,r,z,b,k,x):
    return J(p,n,r,z,*b)*x[0]**k[0]*x[1]**k[1]

def change(p,D,i,back,n,r,k,z,b,x):
    value=0
    for d,u,m in edges(p,D,i,(n,r)[i],k[i],back):
        v=list(k)
        v[i]=u
        value+=m*entry(p,n if i else d,d if i else r,z,b,v,x)
    return value

def tables(c):
    D=9
    for p,x,y,u in product((2,3,5,7),(-1,0,1,3),(0,1,-2),(-2,1)):
        point=(x+y,-y)
        for n,r,k in product(range(D+1),range(D+1),[(0,0),(D,D),(D,0),(3,1)]):
            b=[0,0]
            for i,back in ((0,False),(1,False),(1,True),(0,True)):
                new=b.copy()
                new[i]=0 if back else point[i]
                assert change(p,D,i,back,n,r,k,x-u,b,point)==entry(p,n,r,x-u,new,k,point)
                b=new
                c['whole-box entries']+=1
            assert b==[0,0]
    for p,n in product((2,3,5,7),range(12)):
        for r in range(n+1):
            for x,y in product((-2,0,1,3),(-1,0,2)):
                for j in range(n-r+1):
                    v=comb(n,r)*comb(n-r,j)*C(p,n-r-j,x,x+y,-y)
                    assert v % p**((n-r-j)//p)==0
                    assert ((n-r-j)//p)*p*p >= (n-r-j-p+1)*(p-1)
                    c['valuation tests']+=1
    # At n=3 both nontrivial moves are first-order moves.
    values=[]
    for first,second in ((False,False),(True,False),(True,True),(True,False),(False,False)):
        def f(y):return (2+y)*J(3,3,0,2,2+y if first else 0,-y if second else 0)
        values.append(F(f(1)-f(-1),2))
    assert values==[8,4,6,4,8]
    assert [b-a for a,b in zip(values,values[1:])]==[-4,2,-2,4]
    assert J(3,3,3,2,2,-1)==-1
    assert inverse(3,2)==19
    for p,j,cost,mark in product((2,3,5,7),range(6),range(-3,4),(F(0),F(2,17))):
        b=F(cost,p)-mark
        assert j*cost-p*j*b==p*j*mark
        c['score comparisons']+=1


def cuts(c):
    for G,d,N in product((F(7,8),F(1,2)),(F(1,5),F(2,3),F(1)),(10,20,50)):
        assert N*d>=2*G
        for j in range(-20,21):
            s=d+G*j/(N*10)
            u,v=G+N*(s-d),max(0,G-N*(s-d))
            assert max(0,min(u,v))==max(0,G-N*abs(s-d))
            assert (u>=G)==(s>=d) and (v>=G)==(s<=d)
            for old in (-2,G-1,G,2*G):
                X=max(u,min(old,v))
                Y=max(v,min(old,u))
                if old>=G:assert X>=G and Y>=G
                c['inherited bounds']+=1
        assert G**2/N/(d-G/N)**2<=4*G**2/(N*d**2)
    # Coverage at a common loss e for two levels, including exceptional terms.
    for e,beta,a,b in product([F(1,1000),F(1,7)],[F(0),F(3,5)],range(1,4),range(1,4)):
        assert (e/2+a*beta)+(e/2+b*beta)==e+(a+b)*beta
        assert e/8+a*beta<2*(e/4)+a*beta
        c['intercept differences']+=1

if __name__=='__main__':
    c=Counter()
    tables(c)
    cuts(c)
    s=''.join(Path(__file__).with_name('coefficients.tex').read_text().split())
    for token in (r'0&(n,k_0)&(n-pj,k_0+j)&u_j\binomn{pj}',
                  r'1&(r,k_1)&(r+pj,k_1+j)&(-1)^{pj}u_j\binom{r+pj}{pj}',
                  r'0\lepj\leD',r'4G^2}{Nd^2}',r'(0,2,0,0)&-[Y]a^2=-4&4',
                  r'(3,1,3,1)&-[Y]ab=2&6',r'J_{3,3}=-1',
                  r'v_j=-\sum_{i=0}^{j-1}\binom{pj}{pi}v_iu_{j-i}',
                  r'u_j=(-1)^{pj}',r'9(-28-4Y-2Y^2)'):
        assert token in s,token
    for name,n in c.items():print(name,n)
