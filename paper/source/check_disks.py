"""Check one division, signed digits, grouping by denominators and the parity test."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path

if not __debug__:
    raise SystemExit("Run Python without -O.")


def digits(x):
    return [((1 if x>0 else -1),i) for i in range(abs(x).bit_length()) if abs(x)>>i&1]


def leaf():
    # A single choice of digit positions works on the whole boundary.
    def entry(x,y,z,a,b,c,d):
        return (x-2*a,2*b-y,z-3*c,(3*b+c+d)%7-3,a+d-1)
    ports=list(product(range(4),repeat=3))
    totals=[0]*len(ports)
    disks=defaultdict(lambda:[0]*len(ports))
    for i,xyz in enumerate(ports):
        for bits in product(range(2),repeat=4):
            v=entry(*xyz,*bits)
            totals[i]+=prod(v)
            for pick in product(*(digits(x) for x in v)):
                signs,positions=zip(*pick)
                disks[positions][i]+=prod(signs)
    assert [sum(row[i]<<sum(j) for j,row in disks.items()) for i in range(len(ports))]==totals
    assert min(totals)<0<max(totals) and 0 in totals
    return len(disks)


def boundary(m,X,Y,c):
    q=1<<m
    assert all(0<=a<q*q for a in c) and len(c)==len(Y)
    assert all(len(row)==len(X) for row in Y)
    Z,R=[],[]
    # One division only after the tree is expanded. Same c for all x.
    for i,x in enumerate(X):
        d=q*x-sum(a*y[i] for a,y in zip(c,Y))
        z,r=divmod(d+q*q//2,q*q)
        r-=q*q//2
        assert d==z*q*q+r
        Z.append(z)
        R.append(r)
    return tuple(Z),tuple(R)


def broadcast(X):
    # The root origin guesses the entire boundary word. Each leaf checks one symbol.
    d=len(X)
    for x in range(d):
        assert sum(X[y] for y in range(d) if y==x)==X[x]
    width=max(abs(u).bit_length() for u in X)
    return [tuple(dict((j,s) for s,j in digits(v)).get(i,0) for v in X) for i in range(width)]


def expansion(m,X,Y,c):
    Z,R=boundary(m,X,Y,c)
    assert max(abs(v).bit_length() for v in Z+R)<=m//2+1
    out=[(j-m,Y[i]) for i,a in enumerate(c) for _,j in digits(a)]
    for offset,vals in ((m,Z),(-m,R)):
        for i,row in enumerate(broadcast(vals)):
            e=offset+i
            assert -m<=e<=-F(m,2) or m<=e<=2*m
            out.append((e,row))
    assert [sum(F(2)**e*y[i] for e,y in out) for i in range(len(X))]==list(X)
    return out


def apply_cut():
    # First apply f to the full boundary. At a later cut start again with f.
    for f in product(range(-2,3),repeat=2):
        for P in [((2,2,1),(5,3,1)),((1,-2,2),(-1,0,2))]:
            g=[sum(a*b for a,b in zip(f,row)) for row in zip(*P)]
            for Q in product((-1,0,1),repeat=3):
                t=[sum(a*b for a,b in zip(row,Q)) for row in P]
                assert sum(a*b for a,b in zip(f,t))==sum(a*b for a,b in zip(g,Q))
    P=((2,2,1),(5,3,1))
    for bits in product(range(2),repeat=4):
        a,b,c,d=bits
        assert (1-b)+(2*b-1)*d==(b==d)
    for vals,read in [((1,0,1),(3,6)),((0,1,-1),(1,2)),((1,1,0),(4,8)),((1,0,0),(2,5))]:
        assert tuple(sum(a*b for a,b in zip(row,vals)) for row in P)==read


def grouped(terms):
    d=defaultdict(F)
    for e,x in terms:
        d[max(0,-e)]+=F(x)*F(2)**e
    return d


def parity():
    m=3
    demo=expansion(m,(5,),[(-1,)],[23])
    exp=[(e,x[0]) for e,x in demo]
    assert grouped(exp)=={0:6,1:F(-1,2),2:F(-1,4),3:F(-1,4)}
    assert boundary(3,(5,),[(-1,)],[23])==((1,),(-1,))
    totals=[0,0,0]
    for m in (4,6,8):
        q=1<<m
        # Both coordinates share one numerator. A common fixed multiple of q²
        # is added before the division. Both wide contributions are nonzero.
        for u in range(1,5):
            Y=[(1,-1)]
            c=[q*u+1]
            X=(u+q,-u)
            assert boundary(m,X,Y,c)==((1,0),(-1,1))
            columns=expansion(m,X,Y,c)
            for i,j,z,threshold in product((0,1),(0,1),range(4),range(2*m+4)):
                a=[(e,R[i]) for e,R in columns]
                b=[(e,R[j]) for e,R in columns]
                scale=F(1,1<<z)
                for terms,x in ((a,X[i]),(b,X[j])):
                    groups=grouped(terms)
                    assert groups[0]==x-sum(val for t,val in groups.items() if t>0)

                tail=sum((x*y for t,x in grouped(a).items() for r,y in grouped(b).items()
                          if t+r+z>threshold),F())*scale
                kept=F()
                even=F()
                for (e,x),(r,y) in product(a,b):
                    if max(0,-e)+max(0,-r)+z>threshold:
                        continue
                    value=x*y*F(2)**(e+r-z)
                    if e+r-z>0:
                        assert value%2==0
                        even+=value
                    else:
                        assert -threshold<=e+r-z<=0
                        assert abs(e)+abs(r)<=2*threshold
                        den=max(-e,0)+max(-r,0)
                        assert den<=threshold-z
                        assert max(e,0)+max(r,0)==e+r+den<=threshold

                        kept+=value
                assert tail+kept+even==X[i]*X[j]*scale
                for k,v in enumerate((tail,kept,even)):
                    totals[k]+=int(v!=0)
    assert all(totals)
    return totals


if __name__=='__main__':
    s=(Path(__file__).parent/'gap-patch.tex').read_text()
    illustration=(Path(__file__).parent/'gap-compression.tex').read_text()
    assert r'8X=23Y+64-1' in illustration and r'qX=\sum_i c_iY_i+q^2Z+R' in s
    # The height bound uses r**D <= 2**k. Rounding k/D down
    # before exponentiating could underestimate the number of alternatives.
    book="".join(s.split())
    for formula in (r"r^{D_\square}\le2^k",r"r^{H_0}\big((K+H_0)w+1\big)^{2s-1}",
                    r"2^{(H_0k+w)/D_\square}\le2^w"):
        assert formula in book
    assert 5**2 <= 2**5 and 5 > 2**(5//2)
    for D in range(2,9):
        for k in range(1,20):
            r=1
            while (r+1)**D <= 2**k:
                r+=1
            for h in (1,2,4,7):
                w=(h*k+D-2)//(D-1)
                positions=2**(w//D)
                assert (r**h * positions)**D <= 2**(h*k+w) <= 2**(D*w)
    apply_cut()
    print('Leaf disks and grouped products (tail, retained, even)',leaf(),parity())
