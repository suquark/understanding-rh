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
for K in range(1,12):
    N=4*K
    gamma=4*N**3
    D=2*gamma+2
    F0=N**2+2
    d0=gamma*F0+1
    M=12000*K+3
    for L,H in [(2*M+1,2*M+3),(3*M,3*M),(2*M+1,4*M)]:
        A=max(L,H)
        P=2*F0*(2*K+2*A+1+4*d0)
        for J in [1,3,17]:
            for w in [F0*J*D,2*F0*J*D-1,15*F0*J*D+1]:
                k=J*D*(w//(F0*J*D))
                assert F0*k<=w<2*k*F0 and 4*k<=w and 2*k//D+1<=w
                assert gamma*w<2*k*d0 and 2*k*d0+w<=D*w
                assert 2*(-L+M)<=-L and H+M<=2*H
                for j in [0,1,d0-1,d0]:
                    C=K+j
                    n=(A+j)*w
                    assert P*k>=2*C*w+2*n+1
                    for e in [-C*w-n+1,0,n-1]:
                        assert P*k+e>=n+1 and C*w+e-P*k<=-n-1
                    assert 2*k//D-(A+j+1)*w<=-n-1
assert F(2**4,2**12)==F(1,256)
assert 93==-3+32*3 and abs(-3)<32//2
print("Crossing identities, scaled recursion, terminal counts and exact remainder OK")

def allowed(y,z):
    return min(y % (2**z),(-y) % (2**z))<=F(1,2**z)
assert allowed(F(65,8),3) and allowed(F(65,16),2) and not allowed(F(65,16),3)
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
        dest=next((d for d in sorted(new) if 64*edges[k].count(d)>load[k]),k)
        new[dest]=''.join(sorted(new.get(dest,'')+parts[k]))
    assert sorted(new.values())==groups
    parts=new

actual,proposed=(1,0,1),(1,1,0)
assert sum(actual)==sum(proposed)
assert sum((1<<b)*x for b,x in enumerate(actual))==5
assert sum((1<<b)*x for b,x in enumerate(proposed))==3
for size in range(1,10):
    assert len({sum((1<<b)*x for b,x in enumerate(word))
                for word in product((0,1),repeat=size)})==1<<size

assert [sum(d*(8-d) for d in pair) for pair in [(4,3),(1,2),(2,3)]]==[31,19,27]
terms=[F(1,4),F(-1,4),F(1,1024)]
assert sum(terms)==F(1,1024) and sum(map(abs,terms))==F(513,1024)

# Real route weights need a fixed finite list before selecting a row.
# Check the asymmetric integer margins, including equality in the square test.
H = F(1)
tested = 0
for t,u in product((F(i,4) for i in range(9)),repeat=2):
    for v,w in product((F(i,2) for i in range(9)),repeat=2):
        if 2*(t*t+u*u)>v*v+w*w:
            continue
        assert t+u <= v+w
        for J in (1,3,8):
            a,b = int(J*t)+1,int(J*u)+1
            c,d = int(J*v)+3,int(J*w)+3
            assert min(a,b,c,d)>=1 and max(a,b,c,d)<=int(4*J*H)+3
            assert 2*(a*a+b*b) <= c*c+d*d
            left_loss = (J*t-a+1+J*u-b+1)*H
            right_loss = 2*(a+2-J*t+b+2-J*u)*H+max(c+2-J*v,d+2-J*w)*H
            assert 0<=left_loss<=2*H and 0<=right_loss<=17*H
            assert left_loss+right_loss <= 19*H
            tested += 1
for d in (F(1,16),F(5,8)):
    for v,l in product((F(i,4) for i in range(17)),repeat=2):
        Z = v*v/4+d
        assert Z+l*l-v*l == d+(l-v/2)**2 >= d
print(f"Validated {tested} rounded route inequalities and the square completion.")
