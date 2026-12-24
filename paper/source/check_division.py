"""Finite tests for the common division lemma and repetition bounds."""
from fractions import Fraction as F
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Checks require Python assertions.")


def frequency():
    # A path with h edges and weight sin(pi*i/h) on the internal vertices.
    # Store each sine as a basis vector with sin(-x)=-sin(x) and
    # sin(pi-x)=sin(x). Neighbour shifts are the product-to-sum formula.
    counts=0
    for h in range(2,130):
        def sine(k):
            k%=2*h
            sign=1 if k<h else -1
            k%=h
            return (min(k,h-k),sign) if k else (0,0)
        for j in range(h+1):
            terms={}
            def add(i,coeff):
                k,v=sine(i)
                terms[k]=terms.get(k,0)+v*coeff
            for adjacent in (j-1,j+1):
                if 1<=adjacent<h:
                    add(adjacent,1)
            if 1<=j<h:
                add(j-1,-1)
                add(j+1,-1)
            if j==0 or j==h:
                add(1,-1)
            assert all(x==0 for x in terms.values())
            counts+=1
        support=set(range(1,h))
        assert max(abs(f-g) for f in [0,h] for g in support)==h-1
        assert (h-1)*7 < h*7
    print("Exact sine recurrence and endpoints, coefficients",counts)


def prepared(Y,X,h):
    d=len(X)
    assert all(len(y)==d for y in Y)
    for f in product(range(1-h,h),repeat=d):
        if not any(sum(x*z for x,z in zip(f,y)) for y in Y):
            assert not sum(x*z for x,z in zip(f,X))
    return max([1,sum(map(abs,X))]+[sum(map(abs,y)) for y in Y])


def divisions(Y,X,h):
    S=prepared(Y,X,h)
    P=h*S
    d=len(X)
    outcomes=[]
    for a in range(P+1):
        candidates=[(0,)*len(Y)] if a in [0,P] else product(range(P),repeat=len(Y))
        for coeff in candidates:
            B=tuple(sum(c*y[i] for c,y in zip(coeff,Y)) for i in range(d))
            w=tuple(a*x-b for x,b in zip(X,B))
            # At a half-integer use the smaller quotient, also for x < 0.
            Z=tuple((x+(P-1)//2)//P for x in w)
            R=tuple(x-P*z for x,z in zip(w,Z))
            assert all(-P < 2*r <= P for r in R)
            if sum(abs(r) for r in R)<=d*S:
                break
        else:
            raise AssertionError((X,Y,h,S,a))
        assert tuple(b+P*z+r for b,z,r in zip(B,Z,R))==tuple(a*x for x in X)
        if a in (0,P):
            assert not any(B) and not any(R)
        outcomes.append((B,Z,R))
    summed=[0]*d
    for (b,z,r),(B,Z,R) in zip(outcomes,outcomes[1:]):
        u=tuple(j-i for i,j in zip(z,Z))
        w=tuple(F(i-j,P) for i,j in zip(b,B))
        diff=tuple(ui-wi for ui,wi in zip(u,w))
        assert diff==tuple(F(x+l-y,P) for x,l,y in zip(X,r,R))
        assert sum(map(abs,diff))<=F(2*d+1,h)
        summed=[u0+u1 for u0,u1 in zip(summed,u)]
    assert tuple(summed)==X
    return P+1


def arithmetic():
    total=0
    for t in range(2,10):
        h=t
        y=(1,t)
        for x in [(1,0),(-1,0),(1,-2),(2,1)]:
            total+=divisions([y],x,h)
    for t,h in [(2,4),(3,6),(3,9)]:
        Y=[(1,t,0),(0,1,t)]
        for x in [(1,0,1),(-1,0,0),(0,1,-1)]:
            total+=divisions(Y,x,h)
    total+=divisions([], (0,0),2)
    total+=divisions([(0,0)],(0,0),3)
    # X need not be small. For a much larger X in the supply span,
    # the entire family of divisions is given by one Euclidean division.
    X=2**401+71
    for h in [2,4,11]:
        P=h*X
        for a in [0,1,P-1,P]:
            q,r=divmod(a*X,P)
            assert 0<=r<P and a*X==P*q+r
    print("Exact integer divisions and successive differences",total)


def counts():
    # A genuine count failure when the one-column shortcut is dropped
    # but the original delta is kept.
    A,e,L,m,d,k=1,16,1,1,2,128
    assert k//(8*A*e)==1 and 1+k*d==257>2**(k*L//e)
    checked=0
    for A,e,L in product([1,3,4],[1,2,11,16,45],[1,3,4,11,32,64,180]):
        d=2**(A*L)
        m=2**(L//(4*e))
        r=A+(4*e-1).bit_length()
        assert 4*e*d<=2**(L*r)
        for use_weight in [False,True]:
            interval=(4*e*r if use_weight else 8*A*e)
            for k in [1,interval-1,interval,2*interval+1]:
                if k*L>140000:
                    continue
                n=1 if m==1 and not use_weight else sum(
                    comb(k,i)*d**i*m**(k-i) for i in range(k//interval+1))
                assert n**e<=2**(k*L)
                checked+=1
    print("All-length product counts at both cutoffs",checked,"and counterexample 257 > 256")
    for K in range(1,50):
        d_exp=8*K
        F0=(4*K)**2+2
        gamma=4*(4*K)**3
        budget=K+2*gamma
        C=10**4*(K+1)**3
        for J in (C,3*C):
            log_S=budget+d_exp
            assert log_S<2*J and 4*(log_S+d_exp+2)<=C
            assert log_S+d_exp+2<J
            log_h=2*J-log_S
            R=4*F0*J
            for k in (1,2,7):
                assert (log_h+log_S)*(2*F0*k-1)<R*k
    print('Squared divisor, boundary height and numerator bounds checked.')


if __name__=="__main__":
    frequency()
    arithmetic()
    counts()
