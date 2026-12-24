"""Chord weights, bounds on the replacement and the partition on a path."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from itertools import product, combinations

for N in range(4,19):
    wt=lambda a,b:(b-a)*(N-b+a)
    for a,b,c,d in combinations(range(N),4):
        cross=wt(a,c)+wt(b,d)
        assert cross-wt(a,b)-wt(c,d)==2*(c-b)*(N-d+a)>=2
        assert cross-wt(a,d)-wt(b,c)==2*(b-a)*(d-c)>=2

# A single boundary form f applied to every child, and its pullback.
P = [(4, 4, 2), (5, 3, 1)]
f = (1, -1)
def dot(x, y):
    return sum(a*b for a,b in zip(x,y))

g = tuple(dot(f, column) for column in zip(*P))
assert g == (-1, 1, 1)
for V, reading in [((1,0,1),(6,6)), ((0,1,-1),(2,2)), ((1,1,0),(8,8))]:
    assert tuple(dot(row, V) for row in P) == reading
    assert dot(f, reading) == dot(g, V) == 0
assert dot(f,(4,5))==dot(g,(1,0,0))==-1
assert 8*5 == -23+64-1
assert 23 == 16+4+2+1
assert sum(F(u,2**t) for t,u in enumerate((6,-1,-1,-2))) == 5
assert F(8-2,4)*(8-2-F(1,2))==F(33,4)


def constants():
    count=0
    for K,a in product(range(1,65), (2,5,21)):
        Q0=4*a*(K+1)
        B=48*a*K*Q0**K
        C=12000*K*(K+1)
        J=16*B*(C+2)
        N0=4*K
        F0=N0**2+2
        gamma=4*N0**3
        H0=gamma*F0+1
        D=2*gamma+2
        r=2*F0*(2*J+2*N0+K+H0+1)
        R=2*r+8
        assert 2*(12000*K+3)<J
        assert 197*12*K+8*K <= 3000*K
        assert 2*J>3000*K and 3*(2*8*K)+2 <= 1000*(K+1)
        assert 4*a*12*K*Q0**K==B
        for waiting in range(1,K+1):
            v=Q0**waiting
            assert 4*a*(v//Q0+K)<=v
            assert (waiting+1)+2<waiting*4096
        assert 8*4*D*(R+2*4+1)+4+2 == 32*D*(R+9)+6
        for b in (1,3,17):
            for w in (F0*D*b,2*F0*D*b-1,15*F0*D*b+1):
                k=D*b*(w//(F0*D*b))
                assert F0*k<=w<2*F0*k and 4*k<=w and k%b==0
                depth=(gamma*w)//(2*k)
                assert depth<H0
                assert K*w+4*k*depth<=(K+H0)*w
                assert (2*J+2*N0+K+H0)*w<=r*k<=R*k
                assert (H0+1)*k+w<=D*w
                W=2*w
                u=C*W
                price=4*(C+2)*W
                assert (2*u+1)-price<=-2*u
                assert J*W==4*B*price
                assert 2*u>=4
        count+=1
    for A,e,c,L in product((1,4),(1,7,97),(1,15,128),(1,4,32,400)):
        denom = 8*A*e
        if L >= 4*e:
            assert 8*e+L+2*L <= 8*L
        loss=denom*(c+2*A+1)
        cprime=loss+A+2
        assert cprime*L >= loss*L+A*L+2
        assert 1+2*(2**(A*L)) <= 2**((cprime-loss)*L)
    print("Checked the boundary form, figures and", count, "integer parameter tuples")

def simultaneous():
    # Use the same numerator in both coordinates of X=(0,1), Y=(1,m).
    count = 0
    for high in range(1, 6):
        for low in range(2, 10):
            M = 1 << (high+low)
            for t in range(2, low+1):
                m = 1 << t
                for sign in (-1, 1):
                    # Both coordinates must use this single numerator.
                    b = (sign*(1 << (low-t))) % M
                    x, Y = (0, sign), (1, m)
                    for X, y in zip(x, Y):
                        delta = (X << low) - b*y
                        z, remainder = divmod(delta+M//2, M)
                        remainder -= M//2
                        assert abs(remainder) <= 1 << (low-t)
                        assert (X << low) == b*y + z*M + remainder
                    count += 1
    print("Simultaneous integer remainders", count)


constants()
simultaneous()

# Repeat the partition rule on the seven-vertex path, with unused stubs.
parts={x:x for x in 'ABCDEFG'}
for loads, groups, cuts in [([3,5,5,5,5,5,3],['ABC','DE','FG'],12),
                            ([5,6,4],['ABCDEFG'],4),([7],['ABCDEFG'],0)]:
    edges={k:[] for k in parts}
    for x,y in zip('ABCDEF','BCDEFG'):
        i,j=[next(k for k,s in parts.items() if v in s) for v in (x,y)]
        if i!=j:
            edges[i].append(j)
            edges[j].append(i)
    load={k:2*len(edges[k])+len(s) for k,s in parts.items()}
    assert [load[k] for k in sorted(parts)]==loads and sum(map(len,edges.values()))==cuts
    new={}
    for k in sorted(parts,key=lambda k:(-load[k],k)):
        earlier=set(edges[k]).intersection(new)
        dest=next((d for d in sorted(earlier,key=lambda d:(-load[d],d)) if 64*edges[k].count(d)>load[k]),k)
        new[dest]=''.join(sorted(new.get(dest,'')+parts[k]))
    assert sorted(new.values())==groups
    parts=new

# The boxed products are multiples of two.
assert (F(8)-2)*(F(8)-2-F(1,2))/4 == F(33,4)
assert F(16)-4-4==8

assert [sum(d*(8-d) for d in pair) for pair in [(4,3),(1,2),(2,3)]]==[31,19,27]
