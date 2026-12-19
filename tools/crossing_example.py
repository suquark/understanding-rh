"""A four-by-four crossing example. Standard Python, no external packages.

H = E = 1 and N = 2. The two Vandermonde readers only use the
last letter in each two-letter alphabet, to at most the first power.
Set the first letter to zero, and use the quotient a² = x² = b² = y² = z⁵ = 0.
The dictionary key is (mask of letters, degree in z).
"""
from itertools import product
from math import comb
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("run without -O to check the matrix identities")

def plus(*args):
    out = {}
    for p in args:
        for k, c in p.items():
            out[k] = out.get(k, 0) + c
    return {k: c for k, c in out.items() if c}

def minus(p):
    return {k: -c for k, c in p.items()}

ONE = {(0,0): 1}
Z = {(0,1): 1}
A,X,B,Y = ({(1<<i,0): 1} for i in range(4))
def mul(*args):
    out = ONE
    for p in args:
        out = plus(*({(u|v,i+j): c*d}
            for (u,i), c in out.items() for (v,j), d in p.items()
            if u&v == 0 and i+j <= 4))
    return out

def power(p,k):
    return mul(*([p]*k))

# At N = 2 and u² = 0, ((1+u+u²)(1+zu+(zu)²))² = 1+2(1+z)u.
def fix(u):
    return plus(ONE, mul(plus(ONE,ONE),plus(ONE,Z),u))

def inside(a,x):
    return mul(plus(ONE,minus(a),minus(x),mul(Z,a,x)),
               plus(ONE,minus(a)),plus(ONE,minus(x)),fix(a),fix(x))

def last(a,y):
    return mul(plus(ONE,minus(mul(Z,a)),minus(mul(Z,y)),mul(Z,a,y)),
               plus(ONE,minus(mul(Z,a))),plus(ONE,minus(mul(Z,y))))

def four(a,x,b,y):
    return mul(plus(ONE,minus(mul(Z,a,b))),plus(ONE,minus(mul(Z,x,y))),
               inside(a,x),inside(b,y),last(a,y),last(b,x))

def rs(a,x):
    return ((ONE,{}),(ONE,a),(ONE,ONE),(plus(ONE,minus(mul(Z,x))),plus(ONE,minus(x))))

# Each column of degree d picks the d minus signs on the first side.
layers = [ONE]
for r, s in rs(A,X):
    layers = [plus(mul(v,r),minus(mul(u,s))) for u,v in zip([{}]+layers,layers+[{}])]

U,V = {}, {}
for cols in product(range(5),repeat=4):
    if sum(cols) > 4:
        continue
    p = tuple(sorted((i for i in cols if i), reverse=True))
    if p not in U:
        U[p] = mul(inside(A,X),*(layers[d] for d in cols))
    term = mul(inside(B,Y),*(mul(power(s,d),power(r,4-d))
               for d,(r,s) in zip(cols,rs(B,Y))))
    V[p] = plus(V.get(p,{}),term)

# Check the very polynomial behind the two arrays, still before reading
# the z-prefix or changing the row basis.
assert mul(power(plus(ONE,minus(Z)),4),four(A,X,B,Y)) == plus(
    *(mul(power(Z,sum(p)),U[p],V[p]) for p in U))

keys = list(product(range(2),repeat=2))
def channels(d):
    return [(p,k) for p in sorted(U,key=lambda p:(sum(p), p)) if sum(p)<=d
            for k in range(d+1)]

# For the empty label choose columns (0,1,3,2), sign -1.
# For (1), choose (0,2,3,1), sign +1.  On the right the
# increasing powers of the last letter have coefficient -1.
L = ((-1,0),(0,1))
R = ((-1,0),(0,-1))
def leg(a,x,la,lx,f):
    return sum(la[a][i]*lx[x][j]*f(i,j) for i,j in keys)

def left(p,k,a,x,cross):
    return U[p].get((a+2*x,k-((2-a-x) if cross else 0)),0)

# Read the compensating scalar separately by multiplication, even though
# the Lean implementation computes each weight as a binomial coefficient.
WEIGHTS = power(plus(*(power(Z,i) for i in range(5))),5)
assert [WEIGHTS[0,i] for i in range(5)] == [comb(4+i,4) for i in range(5)]

def right(p,k,b,y,cross,d):
    s = sum(p)+k+((3-b-y) if cross else 0)
    return sum(WEIGHTS[0,d-i]*V[p].get((4*b+8*y,i-s),0) for i in range(d+1))

def generate(d):
    m = 4-d
    # Row pairs in F,G,F',G' are respectively (x,a),(y,b),(x,b),(y,a).
    F = [[leg(a,x,L,L,lambda i,j: left(p,k,i,j,False)) for p,k in channels(d)] for x,a in keys]
    G = [[leg(b,y,R,R,lambda i,j: right(p,k,i,j,False,d)) for p,k in channels(d)] for y,b in keys]
    C = [[leg(b,x,R,L,lambda i,j: right(p,k,i,j,True,m)) for p,k in channels(m)] for x,b in keys]
    D = [[leg(a,y,L,R,lambda i,j: left(p,k,i,j,True)) for p,k in channels(m)] for y,a in keys]
    return F,G,C,D

def products(u,v):
    return [a*b for a,b in zip(u,v)]

def check(d):
    F,G,C,D = generate(d)
    first,second = [],[]
    for x,a in keys:
        row,rev = [],[]
        for y,b in keys:
            u = sum(products(F[2*x+a],G[2*y+b]))
            v = sum(products(C[2*x+b],D[2*y+a]))
            assert u+v == ((x,a)==(y,b))
            row.append(u)
            rev.append(v)
        first.append(row)
        second.append(rev)
    print(f"P={d}, M={4-d}, widths={len(channels(d))},{len(channels(4-d))}")
    print("first",first)
    print("second (crossed)",second)
    if d == 2:
        print("column order (p,k)", channels(d))
        for name,T in zip(("F","G","F'","G'"),(F,G,C,D)):
            print(name,*T,sep="\n")
        for b in (0,1):
            print(f"x=y=a=1, b={b}")
            print("first products ", products(F[3],G[2+b]))
            print("second products", products(C[2+b],D[3]))

def short_example():
    # Validate the hand calculation against the four-letter product and
    # against both pairs of 4 by 12 integer matrices.
    z1 = plus(Z,minus(ONE))
    zz = plus(Z,minus(power(Z,2)))
    n = minus(Z)
    # Each first block has (1-a)(1-x)(1+(z-1)ax) on the two active
    # letters. After multiplication over both blocks and by fix(u), all
    # linear factors cancel modulo u². Three pairings remain in degree four.
    hand = ({}, plus(power(z1,2),power(zz,2),power(n,2)))
    raw = four(A,X,B,Y)
    F,G,C,D = generate(2)
    assert F[3][:3] == [-1,1,-4] and G[2][:3] == [-10,-2,0] and G[3][:3] == [-14,-4,-1]
    for b in (0,1):
        groups = products(F[3],G[2+b])
        assert [sum(groups[k:k+3]) for k in range(0,12,3)] == ([8,-18,6,4],[14,-28,12,4])[b]
        q = [sum(L[1][a]*L[1][x]*R[b][r]*R[1][y]*raw.get((a+2*x+4*r+8*y,k),0)
                 for a,x,r,y in product(range(2),repeat=4)) for k in range(5)]
        assert q == [hand[b].get((0,k),0) for k in range(5)]
        assert sum(q[:3]) == sum(products(F[3],G[2+b]))
        assert sum(q[3:]) == sum(products(C[2+b],D[3]))
        print("b",b,"coefficients",q,"partial sums",sum(q[:3]),sum(q[3:]))

if __name__=="__main__":
    if len(sys.argv) == 2:
        tag = "crossing-rows "
        rows = [line[len(tag):] for line in Path(sys.argv[1]).read_text().splitlines()
                if line.startswith(tag)]
        if len(rows) != 1:
            raise ValueError("expected exactly one set of Lean matrix entries")
        actual = json.loads(rows[0])
        if actual != list(generate(2)):
            raise ValueError("Lean matrix entries differ from the integer polynomial")
        print("All 192 Lean entries agree with the independent polynomial expansion.")
    elif len(sys.argv) > 2:
        raise SystemExit("Usage: python3 tools/crossing_example.py [Lean-example-log]")
    short_example()
    for d in range(5):
        check(d)
    print("All 80 entries verified.")
