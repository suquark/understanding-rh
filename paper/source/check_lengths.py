"""Finite checks for the joint length and height calculation. Exact arithmetic only."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
if not __debug__:raise SystemExit("assertions required")

def count(blocks,A,r,T):
    # Coefficient of x^j counts actual list choices marking length exactly j.
    out={0:1}
    for L,m in blocks:
        new={}
        for j,v in out.items():
            new[j]=new.get(j,0)+m*v
            if m>1:
                new[j+L]=new.get(j+L,0)+2**(A*L)*v
        out=new
    return out,sum(v for j,v in out.items() if r*j<=T)

cases=ties=small=0
for k in range(1,5):
    for blocks in combinations_with_replacement(list(product((1,2,4,9),(1,2,3))),k):
        N=sum(L for L,m in blocks)
        M=prod(m for L,m in blocks)
        for A,c,e in product((1,3),(1,4),(1,2)):
            r=8*A*e
            cp=r*(c+2*A+1)+A+2
            for L,m in blocks:
                assert 1 + 2*2**(A*L) <= 2**((cp-r*(c+2*A+1))*L)
            for T in sorted({N,max(N,r),max(N,r-1),max(N,r+1),max(N,2*r),r*N}):
                counts,listed=count(blocks,A,r,T)
                cases+=1
                assert listed**(8*e) <= M**(16*e)*2**T
                for j in counts:
                    if r*j>T:
                        assert c*T+2*A*(N-j)-r*(c+2*A+1)*j < 0
                        small+=1
                    if r*j==T:ties+=1
                if T==N and M**(4*e)<=2**N:
                    assert listed**e <= 2**N
print('mixed lists',cases,'at equality',ties,'strict exclusions',small)

# Word lengths and heights can be selected after every block size.
cases=0
for ly,lz,by,bz in product((1,2,8),(1,3),(1,3,16),(2,17)):
    for ny,nz in product(range(16), repeat=2):
        N=ly*ny+lz*nz
        if N==0: continue
        for A,e in product((1,2),(1,3)):
            bp,sp=divmod(ny,by)
            bq,sq=divmod(nz,bz)
            logM=F(bp*by+bq*bz,4*e)+A*(sp+sq)
            C=2*A*(by+bz)
            for H in (0,N,7*N):
                T=N+H
                fee=2*logM+F(T,8*e)
                assert fee <= F(5*T,8*e)+C <= F(N+H,e)+C
                if not sp+sq: assert fee<=F(T,e)
                if H==0 and 3*N>=8*e*C: assert fee<=F(N,e)
                cases+=1
print('heterogeneous supplies and heights',cases)

# The coupon at one height cannot give a uniform test at arbitrary height
# without increasing the allowed marked length.
L=24
r=8
cp=35
q=2**L
dim=37
m=dim-1
f=[q**j for j in range(dim-1,-1,-1)]
assert dim<=2**L and m**4<=2**L and cp*L==840
assert all(f[j]-q*f[j+1]==0 for j in range(m)) and f[0]==2**864
assert L//r<L and 864//r>=L
print('height counterexample',cp*L,'vs',864,'entries',dim,'columns',m)
# Singleton blocks must be exempted from marking.
N=e=256
N*=8
assert (1+2*N)>2**(N//e)>2**(N//(8*e))
print('marking every singleton would list',1+2*N,'instead of at most',2**(N//e))
# Count allowable coordinate replacements in a four-site product.
for k in range(1,81):
    for e in range(1,16):
        for s in range(k+1):
            if 32*e*s<=3*k:
                assert 2*(F(k,4*e)+2*s)+F(k,8*e)<=F(k,e)
print('crossing constants at both endpoints passed')

text=''.join((Path(__file__).with_name('comparisons.tex')).read_text().split())
for expr in (r'r=8Ae', r"c'=r(c+2A+1)+A+2", r'M^22^{T/(8e)}',
             r'2^{cT+2A(N-J)-r(c+2A+1)J}<1',r'\eta(H+n)+C', r'An\le\etaH+AL', r'\eta/(2(1+d))'):
    assert expr in text,expr
assert count([(1,2),(1,2),(3,2)],1,8,16)[1]==32

# The two orders in the word test. First fix a word with controlled
# cleared norm, then bound all images of the left factor.
for eta in (F(1,2),F(1,7),F(2,9)):
    for n,h,a,l in product(range(1,21),range(65),range(1,6),range(1,7)):
        c=-(-a//eta)
        e=-(-1//eta)
        k,j=divmod(n,l)
        charge=F(k*l,e)+a*j if h<=c*k*l else a*n
        assert charge<=eta*(n+h)+a*l
    for n,d,dp,h in product(range(1,13), (0,1,3,8), (0,1,7,19), (0,1,11,43)):
        for i in range(n+1):
            b1=(h+d*(n-i)+i)*eta/(2*(1+d))
            b2=(h+dp*i+(n-i))*eta/(2*(1+dp))
            assert b1<=eta*(n+h)/2 and b2<=eta*(n+h)/2
print('Fixed blocks, arbitrary heights and both contractions passed')
