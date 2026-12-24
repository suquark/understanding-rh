"""Modular shares, all output digits, and the integer arrays on several copies."""
# The proof uses base two. Additional parameters exercise the general
# identities with odd primes and large integers.
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod, comb
import re
from paper_test import pieces


# Read the rows of the diagram. Recompute them from the signed terms
# and the positive-end shares without using the printed totals.
layout = pieces['k8layout']
example = layout.split(r'\label{ex:quotient}', 1)[1].split(r'\end{example}', 1)[0]
figure = layout.split(r'\art{fig:quotient}', 1)[1].split(r'\stoppic', 1)[0]

def plotted_rows(fields):
    pattern = r'\\foreach\s+' + re.escape(fields) + r'\s+in\s*\{(.*?)\}\s*\{'
    for data in re.findall(pattern, figure, re.S):
        yield [tuple(int(x.strip().strip('{}')) for x in row.split('/'))
               for row in data.split(',')]

def check_quotient_example():
    m,w,N=1,3,5
    M=2**N
    o=(3,2,2,0)
    z=(3,4,8,-24)
    v=(1,3,13,15)
    u=tuple((t-b)%M for t,b in zip(z,v))
    E=tuple(t-a*2**j for j,(t,a) in enumerate(zip(z,o),m))
    assert u==(2,1,27,25) and E==(-3,-4,-8,-24)
    for frag in (r'm=1,\a=2,\w=3,\N=5',r'o=(3,2,2,0)',r'z=(3,4,8,-24)',
                 r'E=(-3,-4,-8,-24)',r'Z_\Sigma=-9',r'U^+=(1,3,13,15)',
                 r'U^-=(2,1,27,25)',r"S=23",r"S'=0",r"C_\Sigma=-4-7-13-39=-63",
                 r"U_3^-=1",r"S=29",r"S'=26",r'C_3=-15',r'\ref{fig:quotient}',
                 r'A_3=6+8=14',r'\omega_3=1',r'\rho_3=(1+2-d_3)\bmod2'):
        assert frag in ''.join(example.split()),frag

    top, = plotted_rows(r'\x/\u/\uz/\ua/\val/\ad/\total/\bit')
    bottom, = plotted_rows(r'\x/\k/\b/\adj/\a/\y/\p/\v')
    assert len(top)==len(bottom)==2
    for chars in (r'157/0/0/1/1/3-1+4=6/1',r'140/0/1/0/0/4-3+7=8/2',
                  r'123/\uz/\ua/0/0/8-\u+\ad=\val/3',r'106/0/0/0/0/-24-15+39=0/4',
                  r'123/1,141/\bit,159/1,177/1,195/0',
                  r'157/186,140/168,123/150,106/132',
                  r'\a+\y+\p\equiv\v'):
        assert chars in ''.join(figure.split()).replace('{','').replace('}',''),chars
    for row,(x,right,d4,d3,inc,subtr,A,bit) in enumerate(top):
        assert right==(13,7)[row]
        plus=(1,3,right,15)
        minus=tuple((t-r)%M for t,r in zip(z,plus))
        C=tuple(e-r%2**i for i,(e,r) in enumerate(zip(E,plus),m))
        terms=tuple(t-r-c for t,r,c in zip(z,plus,C))
        assert C==(-4,-7,-subtr,-39)
        assert terms==(6,8,inc,0) and inc==16*d4+8*d3
        assert sum(terms)==A==16+8*bit+4+2
        assert (sum(terms[:2])//8%2,right//8%2)==(1,1-row)
        assert (1+o[2]-right//8)%2==bit==row
        x2,K,mid,c_total,eight_k,y,neg_c,total=bottom[row]
        assert x==x2 and c_total==sum(C)==-neg_c and eight_k==8*K
        S,V=sum(minus)%M,sum(plus)%M
        assert (S,V)==((23,0),(29,26))[row]
        assert (K,y)==divmod(sum(z)-V,8) and y==S%8==4+2*mid+1
        assert (eight_k+y+neg_c)%M==total==A
        assert (4*K+y//2-c_total//2)%16==A//2
        assert (8*K+y)%M==S
        assert (right+minus[2])%M==z[2]%M

    assert (27%4,13%4,(27+13)%8)==(3,1,0)
    assert ((0-3-1)//4)%2==(27//4+13//4)%2==1
    # Vary one endpoint over the whole alphabet. The opposite share
    # varies bijectively, the previous A_j and all other pairs stay fixed.
    for j in range(N-m):
        pairs=[((sum(u)-u[j]+a)%M,(sum(v)-v[j]+(z[j]-a)%M)%M) for a in range(M)]
        assert sorted(pairs)==[(S,(sum(z)-S)%M) for S in range(M)]
    print('Both signed quotients, plotted steps and all one-position changes verified.')


check_quotient_example()

def all_splits():
    """Every choice of the four shares of Example 51, including signed floors."""
    z = (3, 4, 8, -24)
    o = (3, 2, 2, 0)
    m, a, N = 1, 2, 5
    w = m + a
    M = 1 << N
    signed = count = 0
    words = set()
    for plus in product(range(M),repeat=N-m):
        total = C = prefix = word = 0
        for j, (x, u, right) in enumerate(zip(z, o, plus), m):
            h = 1 << j
            left = (x - right) % M
            E = x - h*u
            correction = E - right%h
            carry = (total//h)%2
            d = (right//h)%2
            bit = (u+carry-d)%2
            assert (bit-carry+d)%2 == u%2
            inc = x-right-correction
            assert inc == h * (u-right//h)
            assert (total + inc) % h == total % h
            total += inc
            C += correction
            word += h*bit
            assert word == total%(2*h)
            old_bit = (u+prefix//h-d)%2
            prev = prefix%h
            prefix += left
            assert (prefix-correction)%(2*h)==prev+h*old_bit
            assert (word+C)%(2*h)==prefix%(2*h)
        S = prefix%M
        K, y = divmod(sum(z)-sum(plus)%M, 1 << w)
        assert K == S//(1<<w) + (1<<(N-w))*((sum(z)-sum(plus)%M)//M)
        assert y == S%(1 << w)
        assert y%(1 << m) == C%(1 << m)
        final = ((1 << a)*K + y//(1 << m) - C//(1 << m)) % (1 << (N-m))
        assert (final << m)==word==(S-C)%M
        count += 1
        signed += (total < 0)
        words.add(final)
    assert count==32**4 and words==set(range(16)) and signed==878592
    print(count, "splits checked,", signed, "negative corrected sums,",len(words),"possible decoded words.")

all_splits()

def read_pair(a,b,known,h):
    # The next bit of each local share is recovered from its own side.
    # First isolate each summand modulo the current power.
    x,y=0,0
    for j in range(h):
        size=2**j
        assert (known-x-y)%size==0
        bit_sum=((known-x-y)//size)%2
        u,v=(a//size)%2,(b//size)%2
        assert u==(bit_sum-v)%2 and v==(bit_sum-u)%2
        x+=size*u
        y+=size*v
    return x,y

def check_step(A,j,o,E,u,M):
    h=2**j
    assert M%(2*h)==0
    z=h*o+E
    v=(z-u)%M
    s,r=read_pair(u,v,E%h,j)
    assert (s,r)==(u%h,v%h)
    omega,P=divmod(A%(2*h),h)
    d=(v//h)%2
    rho=(o+omega-d)%2
    new=(A+u)%(2*h)
    assert divmod((new-E+r)%(2*h),h)==(rho,P)
    assert (P+h*rho+E-r)%(2*h)==new
    assert (rho-omega+d)%2==o%2
    return new%h!=P,omega,d

totals=Counter()
for j in range(1,7):
    M=2**(j+1)
    for A,o,E,u in product((-11,0,2**j,23),(-3,0,1,4),(-7,0,1,9),range(M)):
        totals[check_step(A,j,o,E,u,M)]+=1
assert len(totals)==8
print('Uncorrected prefix changes, carry and current bits',dict(totals))

sizes=Counter()
for m,a,N,P0 in [(1,1,3,1),(2,1,4,2),(3,1,5,3)]:
    w=m+a
    M=2**N
    h=2**P0
    for z in range(-h*M+1,h*M):
        for S in range(M):
            V=(z-S)%M
            K,y=divmod(z-V,2**w)
            high=(z-V)//M
            assert -h-1<=high<h and (high+h+1).bit_length()<=P0+2
            assert K==S//2**w+2**(N-w)*high
            assert y==S%2**w and y==z-V-2**w*K
            middle=(y//2**m)%2**a
            assert S==(S%2**m+2**m*middle+2**w*K)%M
            sizes[(high<0,high==-h-1)]+=1
assert set(sizes)=={(False,False),(True,False),(True,True)}
print('Integer quotient cases including the negative extreme', dict(sizes))

# All independent choices at two consecutive positions, with both
# signs and wraps. Compare each corrected prefix with the uncorrected
# record and recover the final bits by one subtraction at D.
for z,o in [((-9,4),(3,-1)),((0,0),(0,0)),((13,-5),(-4,2))]:
    M=8
    sums=Counter()
    for u in product(range(M),repeat=2):
        v=tuple((t-a)%M for t,a in zip(z,u))
        P=low=A=C=word=0
        for i in (0,1):
            j=i+1
            h=2**j
            E=z[i]-h*o[i]
            s,r=read_pair(u[i],v[i],E%h,j)
            low+=s
            correction=E-r
            omega=A//h%2
            digit=(omega+o[i]-v[i]//h)%2
            C+=correction
            A+=z[i]-v[i]-correction
            word+=h*digit
            assert word==A%(2*h)
            assert (digit-omega+v[i]//h)%2==o[i]%2
            omega=sum(u[:i])//h%2
            rho=(o[i]+omega-v[i]//h)%2
            P=(P+h*rho+E-r)%(2*h)
            assert P==sum(u[:i+1])%(2*h)==(word+C)%(2*h)
        S,V=sum(u)%M,sum(v)%M
        K,y=divmod(sum(z)-V,4)
        assert P==S==(4*K+2*(y//2)+low%2)%M
        assert C%2==y%2
        assert (2*K+y//2-C//2)%(M//2)==word//2
        sums[S,V]+=1
    assert sums==Counter({(S,(sum(z)-S)%M):M for S in range(M)})

def binary_carries():
    ratio=1/(1-Fraction(1,4))/2
    assert ratio==Fraction(2,3) and ratio/(1-ratio)==2
    tested=0
    for t,J,P0 in ((1,1,8),(1,3,8),(2,1,16),(2,2,32)):
        b,m=2**t,2**(t*J)
        N=m*b*b
        majorant=Fraction(4,3)**(P0+1)
        geometric=sum(ratio**d for d in range(1,N-m+1))
        assert geometric==2*(1-ratio**(N-m))<2
        assert 2*majorant<2**P0
        for sign in (-1,1):
            columns=[]
            for j in range(m,N):
                u=N-j+P0+1
                cap=5**u//4**u
                z=sign*(2**j*cap-1)
                assert max(1,Fraction(abs(z),2**j))<=Fraction(5,4)**u
                assert Fraction(abs(z),2**N)<=majorant*ratio**(N-j)
                columns.append(z)
            assert Fraction(abs(sum(columns)),2**N)<=majorant*geometric<2**P0
            tested+=1
    for P in (64, 2**128):
        a=1024*P
        assert (Fraction(a,32)-P-2)*Fraction(2,3)-1>20*P+16
    assert 128//2==64 and 2**64>16*80*100002000
    assert 2+28*5000<=10**8
    assert 10**8+762+1<=100002000
    assert Fraction(1,16)+Fraction(1,16)<Fraction(1,4)
    return tested
print('Binary sum size and 16n margin checked on',binary_carries(),'examples.')

def correction_budget():
    # Compare powers by their binary exponents. Here only the first
    # two hypotheses on t enter. The full explicit scale is checked
    # in check_prime.py. H=J*t, m=2^H and N=2^(H+2t).
    for J,t in ((100000,272),(2**17,272),(2**18,288),(10**6,320)):
        H=J*t
        assert t>=200 and J<=2**(t//16)
        d=t//16
        b=2**t
        assert d>=12 and t<=16*(d+1)<=2**d
        assert H>=2*10**7 and 2**35*H<=2**(35+2*d)<b
        assert H+6<=H+2*t<=2*H
        # The first-piece bound and the next-row multiplier agree
        # identically after allowing one extra factor Q_row.
        wall=2_000_000*H
        logN,logD,logC=28*wall,30*wall,32*wall
        assert 6+4*H<wall and max(1260060,38003)*H<=wall
        for logB in (40*128,100*H):
            assert H+5000*logB<=60*H+12600*logB<=wall
        assert logD==logN+2*wall and logC==logD+2*wall
        for n in (1,2,15,10**9):
            for step in (1,8*logC):
                logT=step+wall+(n-1)*(step+logD)
                assert 1+logN+logT<wall+logN+logT==n*(step+logD)
        # In the late case 8d>=r+2 and |e|<Lambda. For the early
        # case divide the bit bound by m and use u_j>N/2.
        nu=8*logC
        assert 2*H<=nu==512_000_000*H<2**29*H<b//64
        # Per m, all ordinary and terminal bounds cost < N bits.
        assert 4*(logC+nu)<b*b and 4*nu<b*b//2
        assert 2*logC<=nu < b*b//32
        # Bound the two terminal cuts relative to Lambda.  Small row
        # indices are sufficient to check the linear coefficient identities.
        for sample_m in (2,3,4,1024,10**8):
            for order,step in ((0,1),(sample_m-1,nu)):
                r=sample_m+3*order
                log_lambda=step*r
                log_final=r*logC+step*(r-order)
                assert log_final<=r*(step+logC)<sample_m*b*b
                assert log_final-log_lambda==r*logC-order*step
                ratio_bound=log_final-log_lambda+1+logN
                assert ratio_bound<(r+2)*logC-order*step
                if order:
                    assert 8*order>=r+2 and ratio_bound<0
                else:
                    assert ratio_bound*32<sample_m*b*b
                assert r+1<=4*sample_m<=sample_m**3
        assert 8*(2-1)>=(4*2-3)+2 and 8>4
        assert 1+logN<2*logC
        # Both differences can be negative. Bound 3 N_F by B^10^8.
        assert 2+28*5000<=10**8
        assert 10**8+1+762<=100002000
        assert 16*80*100002000<2**64
        assert Fraction(1,16)+Fraction(1,16)<Fraction(1,4)

correction_budget()

# In characteristic two, multiply by (1+X) using one XOR and one shift.
# This computes every coefficient independently of the formula under test.
mask = 1
bits = full = 0
for z in range(1024):
    for w in range(1,11):
        extracted = 0
        for j in range(w):
            k = 1 << j
            bit = (mask >> k) & 1
            assert comb(z,k)%2 == bit == (z >> j)%2
            extracted += bit*k
            bits += 1
        assert extracted == z % (1 << w)
        if z < (1 << w):
            assert extracted == z
            full += 1
    mask ^= mask << 1
assert full == sum(1<<w for w in range(1,11))
print("All requested bit positions and complete outputs:",bits,full)


def row(value,u):
    # Multiply u copies of (value+Z), without the binomial formula.
    p=[1]
    for _ in range(u):
        a=[0]*(len(p)+1)
        for j,t in enumerate(p):
            a[j] += t*value
            a[j+1] += t
        p=a
    return p


def entry(value,u,e):
    return comb(u,e)*value**(u-e) if e<=u else 0


def distributions(total,length):
    if length==1:
        yield (total,)
        return
    for first in range(total+1):
        for tail in distributions(total-first,length-1):
            yield (first,)+tail


def sectors():
    # Each pair of degree totals gives one array of lists. In particular
    # the choices on separate copies remain distinct at coincident sites.
    entries = diagonal = odd = even = 0
    for signals in ((0,0),(1,2),(5,7),(11,19),(0,2,7)):
        n = len(signals)
        for k in (1,2,4,8):
            values = [comb(z,k) for z in signals]
            polys = [[row(v,u) for u in range(6)] for v in values]
            for a,b in product(range(6), repeat=2):
                any_odd = any_nonzero = False
                powers = list(distributions(a,n))
                rows = list(distributions(b,n))
                assert len(powers) == comb(a+n-1,n-1)
                for u,e in product(powers,rows):
                    raw = prod(p[i][j] if j<=i else 0 for p,i,j in zip(polys,u,e))
                    assert raw == prod(entry(v,i,j) for v,i,j in zip(values,u,e))
                    # Lucas' criterion gives a second test of the odd entries.
                    predicted = all((j|i)==i and (i==j or v%2)
                                    for v,i,j in zip(values,u,e))
                    assert (raw%2 == 1) == predicted
                    if raw:
                        assert all(i>=j for i,j in zip(u,e)) and a>=b
                    if a==b:
                        assert raw == int(u==e)
                        diagonal += 1
                    any_nonzero |= bool(raw)
                    any_odd |= predicted
                    entries += 1
                odd += any_odd
                even += any_nonzero and not any_odd
    assert even and odd
    print('Multi-copy entries, equal totals, odd sectors, nonzero even sectors:',
          entries,diagonal,odd,even)


sectors()
for k in (1,2,4,32):
    assert all(entry(comb(k,k),u,0)==1 for u in (0,1,2,25,1000))
