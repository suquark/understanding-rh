"""Coefficient valuations, exchange of powers, paired shifts and signed intercepts."""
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


def digit(p,i):
    s=0
    while i:
        i,r=divmod(i,p)
        s+=r
    return s


def coeff(p,n,x,z):
    # exp(xU+zU^p/p)
    return sum(x**(n-p*i)*z**i*F(1,factorial(n-p*i)*p**i*factorial(i))
               for i in range(n//p+1))


def factorial_test():
    count=0
    for p in (2,3,5,7):
        cycles=[1]
        nmax=2*p*p
        for n in range(1,nmax+1):
            cycles.append(cycles[-1]+(0 if n<p else
                comb(n-1,p-1)*factorial(p-1)*cycles[n-p]))
        for n in range(nmax+1):
            assert coeff(p,n,1,1)*factorial(n)==cycles[n]
            for x,z in ((1,1),(2,2),(1+p,1),(-1,-1),(F(1,p+1),1)):
                assert (x**p-z)==0 or val(p,x**p-z)>=1
                y=coeff(p,n,x,z)
                # Direct expansion equals F(xU) exp((z-x^p)U^p/p).
                assert y==sum(F(cycles[n-p*j],factorial(n-p*j))*x**(n-p*j)*
                              F(z-x**p,p)**j/factorial(j)
                              for j in range(n//p+1))
                if y:
                    assert val(p,y)+F(n,p-1)>=F(n*(p-1),p*p)
                count+=1
    return count


def exchange_test():
    count=0
    for p in (2,3,5,7):
        for d in range(33):
            for i in range(d+1):
                for j in range(d-i+1):
                    # [Y^i Z^j](x-Y-Z)^d turns into [U^d]exp(xU)(-U)^(i+j).
                    g=d-i-j
                    factor=F(factorial(i)*factorial(j),factorial(d))
                    assert factor*comb(d,i)*comb(d-i,j)==F(1,factorial(g))
                    # Change of local scalar price plus change of the degree score,
                    # divided by lambda log(p)/(p-1).
                    loss=-(p-1)*val(p,factor)-g
                    assert loss==digit(p,i)+digit(p,j)-digit(p,d)
                    assert -(p-1)*val(p,1/factor)+g==-loss
                    # Covector charges for a signal of degree 1 and its p-th power.
                    r=i+j
                    v=val(p,factorial(i)*factorial(j))
                    assert (p-1)*v<=r
                    assert (p-1)*(r+v)<=p*r
                    count+=1
    return count


def pair_test():
    # Coefficient of X^i Y^j u^r v^s, where X=x, Y=y V.
    # Count v and V once. Compare exp(-(u-X)(v-Y)) exp(XY)
    # with exp(-uv) exp(Xv) exp(Yu).
    count=0
    for i,j in product(range(13),repeat=2):
        for k in range(-min(i,j),6):
            r,s=k+j,k+i
            total=F(0)
            for a in range(min(i,j)+1):
                b=k+i+j-a
                assert b+a==s+j   # same counted degree after translation
                total+=F((-1)**(b+i+j)*comb(b,i-a)*comb(b,j-a),
                         factorial(b)*factorial(a))
            assert total==(0 if k<0 else F((-1)**k,
                          factorial(k)*factorial(i)*factorial(j)))
            count+=1
    x=coeff(3,9,1,1)
    assert val(3,x*x)+F(18,2)==5
    assert val(3,F(1,factorial(9)))+F(9,2)==F(1,2)
    return count


def signed_test():
    count=neg=0
    for p in (3,5,7,11,13,17):
        d=F(p-1,p*p)
        r=F(1,p-1)
        def chi(a):
            return r-a*d
        for a,b in product(range(1,p),repeat=2):
            if a+b>=p: continue
            u,v=a*d,chi(a)
            assert u+v==r and chi(a+b)+u==chi(b)
            assert v-chi(a+b)==b*d
            assert a*d+chi(a)==r
            if chi(a+b)<0: neg+=1
            for j in range(20):
                assert j-val(p,factorial(j))+j*chi(a+b)>=0
                assert -val(p,factorial(j))+j*(u+v)>=0
                assert j*(p*d+p*chi(1))>=j+val(p,factorial(j))
                assert val(p,coeff(p,j,1,1))+j*chi(1)>=0
                count+=1
    assert neg>0
    return count,neg


if __name__=='__main__':
    for f in (factorial_test,exchange_test,pair_test,signed_test):
        print(f.__name__,f())

def ep(n,p):
    return n//p - n//(p*p)

def terms(n,p):
    return [f(n)//(f(n-i*p)*p**i*f(i)) for i in range(n//p+1)]

def valuation(n,p):
    assert n
    j = 0
    while n%p == 0:
        n //= p
        j += 1
    return j

def block(j,p):
    v = {j:1}
    for _ in range(p):
        out = {}
        for d,c in v.items():
            for dd,w in ((d-1,d),(d,1),(d+p-1,1)):
                if w: out[dd] = out.get(dd,0)+w*c
        v = out
    return v

from math import factorial as f
for p in (2,3,5,7):
    seq = [1]
    for n in range(1,4*p*p+1):
        seq.append(seq[-1]+(f(n-1)//f(n-p)*seq[n-p] if n>=p else 0))
    for n,v in enumerate(seq):
        assert v == sum(terms(n,p)) and v%p**ep(n,p) == 0
        if n%(p*p)==0:
            assert (v//p**ep(n,p)-(-1)**(n//(p*p)))%p==0
        assert valuation(v,p)-valuation(f(n),p)+F(n,p-1) >= F(n*(p-1),p*p)
    print('p',p,'up to',len(seq)-1)
assert (ep(36,2),ep(36,3)) == (9,8)
assert terms(9,3)==[1,168,3360,2240] and sum(terms(6,3))==81
paths = {(i,j):u*v*block(j,3)[0] for i,u in block(0,3).items()
         for j,v in block(i,3).items() if j<=3}
assert paths[6,3]==720 and sum(paths.values())==5769
assert [ij for ij,x in paths.items() if x%27] == [(6,3)]
assert set(paths)=={(i,j) for i in range(4) for j in range(4)}|{(4,1),(4,2),(4,3),(6,3)}

for p in (2,3,5,7,11,13):
    for j in range(2*p+1):
        nz={i:b%p for i,b in block(j,p).items() if b%p}
        assert nz=={j+p*(p-1):1}
    for n in range(2*p*p+1):
        actual=sum(terms(n,p))
        e=ep(n,p)
        assert val(p,actual)>=e
        assert prod(p for i in range(1,n+1) if i%p==0 and i%(p*p))==p**e
        if n%(p*p)==0:
            assert (actual//(p**e)-(-1)**(n//(p*p)))%p==0
        assert F(n,p-1)+val(p,actual)-val(p,f(n))>=F(n*(p-1),p*p)
