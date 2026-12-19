"""Exact finite tests of slope selection, group factorization and the integer correction.
The matrix examples use their own small times and thresholds."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from itertools import product, permutations
from math import comb, prod
from collections import Counter

counts = Counter()


def mean(x, y, lam):
    return lam*x + (1-lam)*y


def check_slopes():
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


def check_distance():
    eta, slope = F(1,100), F(17,20)
    clamp = lambda z: min(4, max(2, z))
    def Q(t):
        return slope*t+eta*t*t
    def phi(i,s):
        z = clamp(F(s,i)) if i else (4 if s>=0 else 2)
        return (slope+2*eta*z)*s-eta*i*z*z
    for i, j, a, b in product(range(4), range(4), range(-5,29), range(-5,29)):
        x, y = F(a,2), F(b,2)
        assert phi(i+j,x+y) <= phi(i,x)+phi(j,y)
        counts['subadditivity including degree zero'] += 1
        if i*j:
            z = clamp((x+y)/(i+j))
            gap = i*Q(x/i)+j*Q(y/j)-phi(i+j,x+y)
            assert gap == eta*(i*(x/i-z)**2+j*(y/j-z)**2)
            counts['squared distance'] += 1
    for a,b,z in [(2,F(7,2),3),(1,F(3,2),2)]:
        assert clamp((a+2*b)/3) == z
        assert (a-z)**2+2*(b-z)**2 == F(3,2)


# Small integral matrices. Matrix blocks are indexed (destination, source).
def mat(n, f):
    return tuple(tuple(f(i,j) for j in range(n)) for i in range(n))


def I(n):
    return mat(n, lambda i,j: int(i==j))


def zero(n):
    return mat(n, lambda i,j: 0)


def plus(A, B):
    return tuple(tuple(a+b for a,b in zip(aa,bb)) for aa,bb in zip(A,B))


def ktime(k, A):
    return tuple(tuple(k*a for a in row) for row in A)


def minus(A, B):
    return plus(A, ktime(-1,B))


def mul(A, B):
    columns = tuple(zip(*B))
    return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in columns)
                 for row in A)


def chain(n, factors):
    X = I(n)
    for T in factors:
        X = mul(X,T)
    return X


def block(A, times, threshold, take_fast=True):
    return mat(len(A),lambda i,j: A[i][j] if
               ((times[i]-times[j] >= threshold) == take_fast) else 0)


def triangular(letters, repetitions, times, u, v):
    """Count-vector recursion including a possible noncommuting end letter.

    Setting every repetition to 1 gives the separate square-zero slots.
    """
    n = len(times)
    constant = (0,)*len(repetitions)
    e, inv = {}, {}
    fast = {u:{}, v:{}}
    left_inv, right_inv, win, slow = {}, {}, {}, {}
    for a in product(*(range(x+1) for x in repetitions)):
        r = sum(a)
        factors = [T for T,k in zip(letters,a) for _ in range(k)]
        e[a] = chain(n, factors)
        inv[a] = ktime((-1)**r,chain(n, reversed(factors)))
        if r == 0:
            for series in (fast[u],fast[v],win,left_inv,right_inv,slow):
                series[a] = I(n)
            continue
        splits = [(b,tuple(x-y for x,y in zip(a,b)),
                   prod(comb(x,y) for x,y in zip(a,b)))
                  for b in product(*(range(x+1) for x in a))]
        def convolution(X, Y, omit_zero=False):
            value = zero(n)
            for b,c,k in splits:
                if omit_zero and b == constant:
                    continue
                value = plus(value,ktime(k,mul(X[b],Y[c])))
            return value
        assert convolution(e,inv) == zero(n)
        for t in (u,v):
            fast[t][a] = ktime(-1,block(convolution(inv,fast[t],True),times,r*t))
        for t,U in ((u,left_inv),(v,right_inv)):
            U[a] = ktime(-1,convolution(fast[t],U,True))
        win[a] = minus(fast[v][a],convolution(fast[u],win,True))
        slow[a] = convolution(left_inv,e)
        assert block(slow[a],times,r*u) == zero(n)
        assert block(win[a],times,r*u) == win[a]
        assert block(win[a],times,r*v) == zero(n)
        assert convolution(win,right_inv) == left_inv[a]
    return win[repetitions], left_inv, right_inv, slow


def doubling(letters, repetitions, times, u, v, marked=None):
    """Compute all the coefficients by simultaneous doubling in integral matrices.

    marked, when supplied, is an additional letter on the right. It counts
    as one step even in the constant coefficient of the other variables.
    """
    n = len(times)
    nil, unit = zero(n), I(n)
    shapes = list(product(*(range(x+1) for x in repetitions)))
    splits = {a: [(b, tuple(x-y for x,y in zip(a,b)),
                   prod(comb(x,y) for x,y in zip(a,b)))
                  for b in product(*(range(x+1) for x in a))] for a in shapes}
    E = {a: chain(n, [T for T,k in zip(letters,a) for _ in range(k)]) for a in shapes}
    def const(X):
        return {a:X if not any(a) else nil for a in shapes}
    def multiply(X,Y):
        def coefficient(a):
            c = nil
            for b,d,k in splits[a]:
                if X[b] != nil and Y[d] != nil:
                    c = plus(c, ktime(k, mul(X[b], Y[d])))
            return c
        return {a:coefficient(a) for a in shapes}
    def factors(t):
        X, Y = const(unit), const(unit)
        for _ in range(sum(repetitions).bit_length()):
            R = multiply(multiply(X,E),Y)
            def correction(fast):
                return {a:ktime(-1,block(R[a],times,t*sum(a),fast)) if any(a) else unit
                        for a in shapes}
            X,Y = multiply(correction(True),X), multiply(Y,correction(False))
        assert multiply(multiply(X,E),Y) == const(unit)
        return X,Y
    X,Y = factors(u)
    P,Q = factors(v)
    S = multiply(X,E)
    W = multiply(S,Q)
    if marked is None:
        return W[repetitions],X,P,S
    L = const(block(marked,times,u))
    def mark(t,S,Y):
        mu = multiply(multiply(S,L),Y)
        return {a:block(mu[a],times,t*(sum(a)+1)) for a in shapes}
    left = multiply(W,mark(v,multiply(P,E),Q))
    right = multiply(mark(u,S,Y),W)
    return minus(left[repetitions],right[repetitions])


def coefficient(letters, repetitions, times, u, v):
    actual = doubling(letters,repetitions,times,u,v)
    # Independent reference by increasing degree, valid on the same linear maps.
    assert actual == triangular(letters,repetitions,times,u,v)
    counts['doubling against independent factorization'] += 1
    return actual


def check_grid():
    # Coordinates use units of Delta from the left edge of the grid.
    for n in [12, 19]:
        for a in range(8,4*(n-3)):
            for b in range(a+1,4*(n-3)):
                x,y = F(a,4),F(b,4)
                i,j = int(x-F(1,2)),int(y-F(1,2))
                g = [x if t in (i,i+1) else y if t in (j+1,j+2) else F(t)
                     for t in range(n+1)]
                assert g[i] == x and g[j+2] == y
                assert g[0] == 0 and g[n] == n
                for t in range(n):
                    tick=max(0,t-2)
                    assert tick <= g[t] <= g[t+1] <= tick+5
                counts['rational boundary pairs, including repeated cuts'] += 1


def check_pascal():
    for K in range(4,30,2):
        k=K-1
        D=2*k-1
        # Index zero stores the coefficients of f(n,0), index one of f(0,n).
        low, high = [0]*(D+1), [0]*(D+1)
        for i in range(D+1):
            j=D-i
            w=(-1)**j*comb(D,i)
            if i>=k:
                for t in range(j+1):
                    low[i+t] += w*(-1)**(j-t)*comb(j,t)
            else:
                for t in range(i+1):
                    high[j+t] += w*comb(i,t)
        assert low == hermite(k)
        assert high == [(-1)**n*a for n,a in enumerate(low)]
        counts['Pascal diagonals'] += 1


def window(letters,times,u,v):
    return coefficient(letters,(1,)*len(letters),times,u,v)[0]


def check_one_slot():
    T = ((0,0),(1,1))
    H = ((0,0),(1,0))
    for a,b,w in ((T,T,ktime(-1,H)),(T,H,ktime(-1,H)),(H,H,zero(2))):
        assert window([a,b],(0,2),1,2) == w
    assert mul(T,H) != mul(H,T)
    # Commuting but nondiagonal integer matrices.
    A = ((0,1,1),(1,0,2),(-1,3,1))
    B = plus(mul(A,A),I(3))
    C = minus(mul(A,B),ktime(3,A))
    xs = [A,B,C]
    for times,u,v in [((0,2,3),1,2),((0,4,7),2,5),((8,1,-1),1,7),
                      ((0,0,12),3,6)]:
        base = window(xs,times,u,v)
        for perm in permutations(xs):
            assert base == window(perm,times,u,v)
            assert base == doubling(perm[:-1],(1,1),times,u,v,perm[-1])
            assert base == window([*perm[:-1],block(perm[-1],times,u)],times,u,v)
            assert base == window([block(perm[0],times,v,False),*perm[1:]],times,u,v)
            counts['ordered triples (both projections)'] += 1
        # One separately marked occurrence and three repeated occurrences.
        H = block(B,times,u)
        assert window([A,A,A,H],times,u,v) == coefficient([A,H],(3,1),times,u,v)[0]


def hermite(K):
    a = [0]*(2*K)
    for j in range(K,2*K):
        for l in range(2*K-j):
            a[j+l] += (-1)**l*comb(2*K-1,j)*comb(2*K-1-j,l)
    return a


def check_forcing():
    T = ((1,1,-1),(1,1,-1),(1,1,-1))
    assert mul(T,T) == T
    for k in range(2,13):
        K = k+1
        d, times, u, v = K//2, (0,2,2*K+1), 1, 7
        a = hermite(k)
        _, U, V, S = coefficient([T],(2*k-1,),times,u,v)
        ans = zero(3)
        for i in range(k,2*k):
            right = minus(ktime(1+(-1)**i,T),I(3))
            ans = plus(ans,ktime(a[i],plus(S[i,],mul(U[i,],right))))
            if K == 2*d and max(times)-min(times)<d*v:
                total = zero(3)
                for j in range(i-d+1):
                    W = coefficient([T],(i-j,),times,u,v)[0]
                    total = plus(total,ktime(comb(i,j),mul(W,V[j,])))
                assert total == U[i,]
                counts['truncated fast sums'] += 1
        assert ans == T
        counts['idempotent identities'] += 1


def check_corrections():
    # d*=2 slots, K=4, one scale. Clear all denominators by Gamma^2.
    # Test the complete algebraic identity on a block with large displacement,
    # including the uncorrected terms. No claim about prime tags in this toy.
    T = ((1,1,-1),(1,1,-1),(1,1,-1))
    K, gamma, times, u, v = 4, 7, (0,3,9), 1, 6
    assert max(times)-min(times)<2*v
    A = plus(ktime(2,I(3)), T)
    L = plus(ktime(gamma,T), A)
    marked = block(A,times,u)
    assert mul(T,marked) != mul(marked,T)
    k = K-1
    _,_,V,_ = coefficient([T],(k*2-1,),times,u,v)
    ans = zero(3)
    a = hermite(k)
    for i in range(k,2*k):
        for j in range(i-2+1):
            r = i-j
            lhs = ktime(gamma**2,coefficient([T],(r,),times,u,v)[0])
            total = zero(3)
            for t in range(3):
                normal = coefficient([T,L,A],(r-2,2-t,t),times,u,v)[0]
                if t:
                    projected = coefficient([T,L,A,marked],(r-2,2-t,t-1,1),times,u,v)[0]
                    assert projected == normal == doubling([T,L,A],(r-2,2-t,t-1),times,u,v,A)
                    counts['projected nonzero pad terms'] += int(normal!=zero(3))
                    normal = projected
                total = plus(total,ktime((-1)**t*comb(2,t),normal))
            assert total == lhs
            right = minus(ktime(1+(-1)**i,T), I(3))
            ans = plus(ans,ktime(a[i]*comb(i,j),mul(mul(total,V[j,]),right)))
    kept = block(ans,times,2*K*u)
    assert kept == block(ktime(gamma**2,T),times,2*K*u) != zero(3)
    assert counts['projected nonzero pad terms']
    return kept[2][0]


if __name__ == '__main__':
    check_grid()
    check_pascal()
    check_slopes()
    check_distance()
    check_one_slot()
    check_forcing()
    kept = check_corrections()
    for key,value in counts.items():
        print(key, value, sep=' = ')
    print('far block (cleared denominators) =',kept)
    print('OK')
