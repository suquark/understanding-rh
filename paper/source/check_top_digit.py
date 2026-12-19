"""Upper-digit subtraction, power readout, support and tangent inequalities."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from itertools import product


count = 0
for q,e,r in [(2,3,3),(3,2,3),(5,2,2)]:
    Q = q**(e-1)
    N = Q*q
    for zz in product(range(N),repeat=r):
        low = tuple(x % Q for x in zz)
        v = tuple(x // Q for x in zz)
        for A in range(N):
            B = (sum(zz)-A)%N
            for mask in range(2**r):
                left = sum(u for i,u in enumerate(low) if (mask >> i)&1)
                X = (left-A)%N
                Y = (B-sum(low)+left)%N
                assert X%Q == Y%Q
                assert (Y//Q-X//Q-sum(v))%q == 0
                count += 1
assert 18+9==11+16==27 and 27%25//5==0
X,Y=(18%5-11)%25,(16-9%5)%25
assert (18%5,9%5)==(3,4) and (X,Y)==(17,12) and X%5==Y%5==2
assert (Y//5-X//5)%5==18//5+9//5==4
assert (2-3-1)%5==3 and (2-3-3)%5==1
print('Partition and upper-digit subtraction:',count,'cases.')

# Rows of the map from powers to the basis vector at the target vertex.
from math import comb
for q in (2,3,5,7,11):
    M = [[(int(k == 0) - comb(q-1,k)*(-a)**(q-1-k))%q
          for k in range(q)] for a in range(q)]
    for z in range(q):
        assert [sum(c*pow(z,k,q) for k,c in enumerate(row))%q for row in M] == [
            int(z==a) for a in range(q)]
    for n in (1,2,3):
        assert {sum(t) for t in product(range(q),repeat=n)} == set(range(n*(q-1)+1))
print('Upper-digit power readout and degree counts for q=2,3,5,7,11.')

for end, u2,u3, v1 in [(484,300,200,-16),(734,45,40,649)]:
    assert v1==end-u2-u3
for n in range(-125,126):
    for u2,u3 in product(range(25),repeat=2):
        v1=n-u2-u3
        rem=v1%25
        assert rem==(n-u2-u3)%25
        assert (v1-rem)%25==0 and rem+25*((v1-rem)//25)==v1
print('Integer and residue records agree.')

for k in [2,7,19,32]:
    B=2*k
    d0=F(1,B**200)
    a,b=-d0,2*d0
    w=F(1,B**250)
    eps=F(1,B**50)
    chi=F(1,B**12)
    for i in range(2,k+1):
        lo,hi=F(1,i)-chi,F(1,i)+chi
        c0=hi*(a-w)+(1-hi)*b
        c1=lo*a+(1-lo)*(b+w)
        A=2*k-F(i-2,4)
        lam=(b-c0)/(b-a)
        beta=min(2*k*lam,A*(1-lam)/(i-1))/(1+eps)
        U,Vv=beta/(b-c0),beta/(c0-a)
        assert U*(b-a+w)<=2*k and Vv*(b+w-a)<=A/(i-1)
        assert U*(b-c1)>=(A-F(1,4))/i
        for s,r in product(range(-3,4),repeat=2):
            f=max(0,U*(b*s-r))
            g=max(0,Vv*(r-a*s))
            assert (f<=g if r>=c0*s else g<=f)
print('Support inequalities at the two rays and on both half-planes passed.')

Q=F
def bend_count():
    tests, ties = 0, 0
    # Last singleton and coincident interior knots exercise interval ties.
    for ts in [(Q(1), Q(2), Q(3), Q(4)), (Q(1), Q(2), Q(2), Q(4)),
               (Q(1), Q(2), Q(4), Q(4)), (Q(1), Q(4))]:
        delta, height = Q(1, 8), Q(1, 256)
        alpha = height / (4*len(ts)*(ts[-1]+1))
        a = alpha * delta / 8
        for j in range(28, 133):
            s = Q(j, 32)
            raw = [height/2 + alpha * sum(s-t for t in ts[:k+1]) for k in range(len(ts)-1)]
            for dx in product((-a, Q(0), a), repeat=len(raw)):
                bx = [b+x for b, x in zip(raw,dx)]
                assert 0 < max(bx) < 2*height
                winners = [i for i in range(len(raw)) if bx[i] == max(bx)]
                ties += len(winners) > 1
                fy = max(s-1, 2*s-3)
                gy = max(7-2*s, 4-s)
                for k in winners:
                    assert ts[k]-delta <= s <= ts[k+1]+delta
                    for z in range(len(raw)):
                        by = [b-(i == z)*a for i,b in enumerate(bx)]
                        plus = min(fy+max(bx), gy+max(bx))
                        minus = min(fy+max(by), gy+max(by))
                        assert 0 <= plus-minus <= a*(k == z)
                        tests += 1
    assert ties
    return tests, ties


print('Bend inequalities and ties',bend_count())

# Test the total allowed loss at every vertex, including the smallest field.
for q,m,b in product([2,3,5,1000003],[1,2,37],[1,9,256]):
    eps=F(1,b)
    delta=eps/(2*m*(q-1))
    assert delta>0 and m*(q-1)*delta+eps/2==eps
print("Sum of the degree losses and the comparison tolerances OK.")
