"""Finite checks of subset insertion, removal and averaging two probability tables."""
from fractions import Fraction as F
from itertools import product
from math import comb

if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")


def subsets(q, n):
    return tuple(u for u in range(1 << q) if bin(u).count("1") == n)


def apply(I, i, insert):
    flag = 1 << i
    if bool(I & flag) == insert:
        return I, 0
    n = bin(I & (flag - 1)).count("1")
    return I ^ flag, 1 if n % 2 == 0 else -1


def ordered(I, i, j, plus):
    k, m = (i, j) if plus else (j, i)
    J, a = apply(I, k, plus)
    K, b = apply(J, m, not plus)
    return K, a*b


def identities():
    count = 0
    for q in range(2, 9):
        for level in range(1, q):
            old = subsets(q, level)
            assert len(old) == comb(q, level)
            for i, j in product(range(q), repeat=2):
                for I in old:
                    x, f = ordered(I, i, j, True)
                    y, g = ordered(I, i, j, False)
                    if i == j:
                        assert f+g == 1
                        assert not f or x == I
                        assert not g or y == I
                    else:
                        assert (not f and not g) or x == y != I and f == -g
                        assert (f+g) % 2 == 0
                    count += 1
            # On every nonzero slice indexed by i, one can read both orders.
            for i in range(q):
                for plus in (True,False):
                    assert any(ordered(I,i,i,plus) == (I,1) for I in old)
    print("Subset operator pairs on basis elements",count)


def signed_transitions(q, level, insert):
    src = subsets(q,level)
    dst = subsets(q,level+1 if insert else level-1)
    result = {}
    for I, i in product(src, range(q)):
        J, c = apply(I,i,insert)
        if c:
            assert c in (-1,1) and J in dst
            result[I,i,J] = c
    return result


def maps():
    # Compare both transmitted tensors with the two local implementations.
    # The index i is moved. The second index has two letters and is stationary.
    base = ((0, -3), (2, 5))
    checked = 0
    for n in (1,2):
        vals = tuple(product(range(2),repeat=n))
        q = len(vals)
        def entry(j,w):
            a=1
            for u,v in zip(vals[j],w):
                a *= base[u][v]
            return a

        for level in range(1,q):
            old = subsets(q,level)
            assert all(len(subsets(q,r)) == comb(q,r) for r in (level-1,level,level+1))
            I = signed_transitions(q,level,True)
            D = signed_transitions(q,level+1,False)
            B = signed_transitions(q,level,False)
            J = signed_transitions(q,level-1,True)
            for S,T,i,w in product(old,old,range(q),vals):
                row = []
                for plus,first,last,sent in ((True,I,D,level+1),(False,B,J,level-1)):
                    z=0
                    for j in range(q):
                        b,c = (i,j) if plus else (j,i)
                        coeff = sum(first.get((S,b,Y),0)*last.get((Y,c,T),0)
                                    for Y in subsets(q,sent))
                        assert coeff in (-1,0,1)
                        U,sign = ordered(S,i,j,plus)
                        assert coeff == (sign if U == T else 0)
                        z += entry(j,w)*coeff
                    row.append(z)
                assert sum(row) == (entry(i,w) if S==T else 0)
                if S==T:
                    assert row == ([0,entry(i,w)] if S>>i&1 else [entry(i,w),0])
                checked += 1
    print("Signed tensor entries from the two transmission orders",checked)


def levels():
    checked=0
    for r in range(2,8):
        for n in range(1,4):
            q=r**n
            R=[comb(q,j) for j in range(q+1)]
            a=[F(R[j],R[j-1]) for j in range(1,q+1)]
            assert a[0]==q and a[-1]==F(1,q)
            for j in range(1,q):
                assert a[j-1]==F(q-j+1,j)>a[j]==F(q-j,j+1)
                for x in (a[j],(a[j]+a[j-1])/2,a[j-1]):
                    # Use the alphabet of size q, including grouped copies. The ratios bound 2^(c/w).
                    assert R[j+1] <= x*R[j] and x*R[j-1] <= R[j]
                    checked+=1
    print("Adjacent level bounds, including ties",checked)


def mixed_bound():
    # Check the four simultaneous endpoint choices, including negative prices
    # and either sign of the mixed excess.
    count = 0
    for a,b,c,d in product(range(-1,2),repeat=4):
        gamma = b+c-a-d
        slope = F(a-c+b-d,2)
        cap = max(abs(a-c),abs(b-d))
        assert abs(slope)<=cap and abs(gamma)<=2*cap
        for t in (F(0),F(1,3),F(1,2),F(1)):
            paired = (1-t)*a + t*d
            for h in range(5):
                theta = t*(1-t)/2**h
                assert min(1-t-theta,theta,t-theta)>=0
                def mix(x,y):
                    return (1-t-theta)*a+theta*(x+y)+(t-theta)*d
                assert mix(b,c)==paired+theta*gamma
                assert mix(d+slope,c)==mix(b,a-slope)==paired+theta*gamma/2
                assert abs(theta*gamma)<=F(cap,2**(h+1))
                count+=1
    # Sizes are 2**r. One application adds C, each halving adds C.
    for bits,h,C,M,n in product(((0,1),(1,3,2),(3,)), range(5), (0,3), (0,4), (1,2,9)):
        paid = F(0)
        for r in reversed(bits):
            paid += C
            for _ in range(h):
                paid += C
            paid += F(M*n*r,2**(h+1))
        assert paid/n == F(len(bits)*(h+1)*C,n)+F(M*sum(bits),2**(h+1))
    print("Synchronous comparisons, signs and power normalization",count)


def average(Q,P):
    return sum(q*p for q,p in zip(Q,P))


def half(Q,P,target):
    # Flatten each two-row table column by column.
    a,b = Q[::2],Q[1::2]
    x,y = target[::2],target[1::2]
    assert sum(a)==sum(x) and sum(b)==sum(y)
    assert all(u+v==j+k for u,v,j,k in zip(a,b,x,y))
    E=[max(F(0),u-j) for u,j in zip(a,x)]
    F1=[max(F(0),v-k) for v,k in zip(b,y)]
    h=sum(E)
    assert h==sum(F1)>0
    G=[p-q for p,q in zip(P[::2],P[1::2])]
    mid=sum((e+f)*g for e,f,g in zip(E,F1,G))/(2*h)
    assert abs(mid) <= max(map(abs,G))
    # Use the alternate bound on precisely the indicated amount of mass.
    A=sum(e*(mid-g) for e,g in zip(E,G))
    B=sum(f*(g-mid) for f,g in zip(F1,G))
    new=[(v+w)/2 for v,w in zip(Q,target)]
    assert average(new,P)==average(Q,P)+A==average(Q,P)+B
    assert abs(A)<=h*max(map(abs,G))
    # The true bound can also take the cheaper of the two implementations.
    priceA=sum(v+min(F(0),mid-g)*q for v,q,g in zip(
            (p*q for p,q in zip(P[::2],a)),a,G))
    priceB=sum(v+min(F(0),g-mid)*q for v,q,g in zip(
            (p*q for p,q in zip(P[1::2],b)),b,G))
    assert priceA+average(b,P[1::2])<=average(new,P)
    assert priceB+average(a,P[::2])<=average(new,P)
    return new, (A>0)-(A<0)


def transport():
    counts={-1:0,0:0,1:0}
    tables=active=0
    for w in product(range(3),repeat=6):
        if not sum(w): continue
        target=[F(a,sum(w)) for a in w]
        p=sum(target[::2])
        Q=[f*(x+y) for x,y in zip(target[::2],target[1::2]) for f in (p,1-p)]
        tables+=1
        if Q==target: continue
        active+=1
        for vals in ((-3,1,2,-2,1,0),(3,-1,-2,2,-1,0),(-4,-5,0,-1,1,0)):
            P=list(map(F,vals))
            R=Q[:]
            for n in range(1,4):
                R,sign=half(R,P,target)
                counts[sign]+=1
                assert all((r-v)*2**n==q-v for r,v,q in zip(R,target,Q))
    print("Two-row probability tables, nonproduct cases, signs of the change",tables,active,counts)
    assert min(counts.values())>0


if __name__ == "__main__":
    identities()
    maps()
    levels()
    transport()
    mixed_bound()


# At a fixed exponent, charged words have a common length bound.
from fractions import Fraction as _Q
from itertools import product as _product
from math import floor as _floor
for D,M in ((2,6),(5,18),(8,81)):
    for p,q,r in _product([_Q(0),_Q(1,7),_Q(D-1)],[_Q(0),_Q(2,9),_Q(D-1)],
                           [_Q(0),_Q(1,2),_Q(7,13),_Q(1)]):
        u,v=(_Q(1+_floor(M*x),M) for x in (p,q))
        s=_Q(_floor(M*r),M)
        assert _Q(1,M)<=min(u,v)<=max(u,v)<=D and p<=u and q<=v
        assert (1-s)*u+s*v<= (1-r)*p+r*q+_Q(D+1,M)
    for N in (1,7,11):
        for b in (0,_Q(1,3),N*D-_Q(1,M),N*D):
            if b<N*D:
                assert _floor(M*(b+D))<=M*(N+1)*D
for u,v in _product(range(-16,17),repeat=2):
    assert max(abs(v)-abs(u),0)==max(u+v,0)+max(u-v,0)-max(2*u,0)
print("Paid projection bounds and the three segment supports checked.")
