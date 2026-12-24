"""Injections at two sites, the fixed carry and the two angular losses."""
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
if not __debug__:
    raise SystemExit("Enable assertions.")
base = Path(__file__).parent
read = ''.join((base/'factors.tex').read_text().split())
depth = ''.join((base/'k8increment.tex').read_text().split())
assembly = ''.join((base/'k8assembly.tex').read_text().split())
assert r'W(\{O,D_-,zD\})-W(\{O,D_-,xD\})\le(z-x)/2' in assembly
for expected in (r'\sum_ue_u^{K_1}\otimese_{f_i(u)}^{K_2}',
                 r"p_0=p(T'),\qquadp_a=p(T')+aB",r'p_1\lep(Y)+aW(K_2)\logr',
                 r'p_a\le(1-a)p_0+ap_1'):
    assert expected in read, expected
for expected in (r'\rho_j=f+\omega_j-d_j',r'\JJ(T_{j*})\preceq\Pi_j',
                 r'\widetildeC_\kappa(\theta)=C_\kappa(\mathcalA_\theta)+\JJ(T_{j*})-\Pi_j',
                 r'\theta=\gamma',r'\theta=1',
                 r'\widetildeC_\kappa(\gamma)\preceqn\intI\dd\Lambda',
                 r'\widetildeC_\kappa(1)\preceqn\intI\dd\Lambda+\Delta_j+ncv_\star',
                 r"\JJ(\mathcalP_{j+1})-\JJ(\mathcalP'_j)-\Pi_j\le\Delta_j",
                 r'v_\stars_+\gev_\star\Phi',r'\lambda=\gamma\sigma/(1-\gamma)\in(0,1)',
                 r'(1-\lambda)\gamma+\lambda=v_\star',
                 r'\widetildeC_\kappa(v_\star)\preceqn\intI\dd\Lambda+\lambda(\Delta_j+ncv_\star)',
                 r'c-\frac{3c}{T_0}\preceq\frac{\JJ(T_{j*}^V)-\Pi_j}{n}\preceqc+\lambda(\Delta_j/n+cv_\star)-\int(S-I)\dd\Lambda',
                 r'\JJ(T_{j*}^V)-\Pi_j\succeqG_V-E\gen(c-3c/T_0)',
                 r'\int(S-I)\dd\Lambda\preceq\lambda(\Delta_j/n+cv_\star)+3c/T_0',
                 r'2\gammas\ler\leT_0s',r"\int\big(S(2P)/2-I(P')\big)"):
    assert expected in depth, expected

# For each central index test the maps on the sum over all first letters.
# The second site receives the central index only at the chosen fraction.
rows=0
for b in range(1,7):
    for bijection in permutations(range(b)):
        pairs=list(enumerate(bijection))
        assert sum(u==0 for u,v in pairs)==1
        back={v:u for u,v in pairs}
        assert [(u,back[v]) for u,v in pairs]==[(u,u) for u in range(b)]
        assert [(u,bijection[back[v]]) for u,v in pairs]==pairs
        rows+=b
# The second alphabet can be larger. Its unused basis vectors map to zero.
for b in range(1,6):
    for image in permutations(range(b+2),b):
        restore={v:u for u,v in enumerate(image)}
        assert all(restore[image[i]]==i for i in range(b))
        assert sum(v not in restore for v in range(b+2))==2
# The two maps E->E send the same input 0 to distinct outputs.
# No single inverse works at a site lacking i.
assert (0,1).index(0)!=(1,0).index(0)
print("Local inverse of the selected bijection",rows)

# Cyclic groups, including composite moduli. Keep the test for the
# reversible change of one share whenever the offset is available.
count=0
for q in range(2,11):
    for g,f in product(range(q),repeat=2):
        old={(u,(g+f-u)%q) for u in range(q)}
        shifted={((u-g)%q,v) for u,v in old}
        assert shifted=={(u,(f-u)%q) for u in range(q)}
        assert {((u+g)%q,v) for u,v in shifted}==old
        count+=len(old)
print("Reversible translation of both lists of shares",count)
# The zero scale cannot be implemented by summing all labels modulo two.
assert sum([1,1])%2==0 and [1,1][0]==1
# A genuinely earlier assignment is required. With X=Y and f=g
# the sum is zero identically in characteristic two.
assert all((x+x)%2==0 for x in range(2))
assert set((x+y)%2 for x,y in product(range(2),repeat=2))=={0,1}

# The prefix and carry are independent of the whole current table.
# The current bit d stays at D_+ and must be added back to recover f.
updates=without_carry=without_d=0
for j in range(1,6):
    h=2**j
    for A,v in product(range(2*h),repeat=2):
        carry,P=divmod(A,h)
        d,r=divmod(v,h)
        for f,E in product((0,1),(-7,0,6)):
            u=(h*f+E-v)%(2*h)
            rho=(f+carry-d)%2
            new=(A+u)%(2*h)
            assert (new-E+r)%(2*h)==P+h*rho
            assert (rho-carry+d)%2==f
            without_carry+=(rho+d)%2!=f
            without_d+=(rho-carry)%2!=f
            updates+=1
assert without_carry==without_d==updates//2
print("Recovered bits and failures omitting either input",updates,without_carry,without_d)

# On the right semicircle use rational points from the half-angle parameter.
# Compare actual supports with the triangular overlap and all three copy bounds.
for H in (1,2,9,2**100):
    for t in [F(k,32) for k in range(-32,33)]+[F(k,8*H) for k in range(-8,9)]:
        s,r=(1-t*t)/(1+t*t),2*t/(1+t*t)
        assert s*s+r*r==1 and s>=0
        a,b=max(0,s-H*r),max(0,s+H*r)
        assert min(a,b)==max(0,s-H*abs(r))<=s*max(0,1-H*abs(r))
        for x,z in ((0,F(1,99)),(0,1),(F(1,16),1),(F(1,8),F(5,6))):
            assert 0<=max(z*s,a)-max(x*s,a)<=(z-x)*s*(r>0)

# The old prefix contributes a fixed carry copy. After changing the prefix
# its new cost need not be the same. Only its interpolated part is paid.
checked=0
wrong_site=0
for B in (16,17,31,100,256):
    e=F(1,B**120)
    eta=F(1,B**2)
    sigma=F(1,B**45)
    gamma=F(1,B**60)
    assert e==gamma*gamma
    star=gamma*(1+sigma)
    lam=(star-gamma)/(1-gamma)
    assert 0<lam<1 and gamma<star<1
    assert lam==gamma*sigma/(1-gamma)
    assert (1-lam)*gamma+lam==star
    for n,c in product((1,3,16),(F(1,2),F(1))):
        fee=n*c*star
        assert lam*fee<=n*c*e and fee==n*c*star
        previous,delta,vertical=F(19,3),n*c/2,n*c
        E=F(5,B**200)
        assert E<e/2
        for h,v in product((F(0),F(1,3),F(1)),repeat=2):
            # Unknown common split cost plus independent errors, before
            # adjoining the previous factors. The vertical copy starts first.
            ordinary=F(29,7)+h*E
            with_copy=F(29,7)+vertical+v*E
            assert with_copy-ordinary >= vertical-E
            for paid0,paid1 in product((0,fee/2,fee),repeat=2):
                # Subtract the same earlier factor at both endpoints.
                p0=previous+paid0
                p1=previous+ordinary+delta+paid1
                for reduced in (ordinary,ordinary/2,F(0)):
                    upper=(1-lam)*(p0+reduced)+lam*p1-p0
                    assert upper==ordinary+lam*(delta+paid1-paid0)-(1-lam)*(ordinary-reduced)
                    assert upper<=ordinary+lam*(delta+fee)
                    for input_cost in (F(0),F(1,5),2*n):
                        left=input_cost+reduced-ordinary
                        right=input_cost+p1-p0-ordinary
                        assert left<=input_cost and right<=input_cost+delta+fee
                        mix=(1-lam)*left+lam*right
                        assert mix==upper+input_cost-ordinary
                        assert mix<=input_cost+lam*(delta+fee)
                    if paid1>paid0 and reduced==ordinary:
                        assert upper>ordinary+lam*delta
    assert 3*gamma*(2*gamma+e)/2<=4*gamma**2
    assert 8*e/(gamma*sigma) + gamma/2 <= eta
    assert 7*eta <= F(1,B)
    T=B**120
    for s in (F(1),1+2*eta,F(3,2),2-2*eta,F(2)):
        for psi in ((1-6*eta)*s,s):
            x=gamma*min(psi,B**20*min(s-1,2-s))
            inner=1+2*eta<=s<=2-2*eta
            y=x*(1+sigma*inner)
            assert y-x==gamma*sigma*psi*inner
            H=256**6000
            for slope in (F(-1),F(-1,H),F(-1,2*H),F(0),gamma,2*gamma,F(1),T,T+1):
                r=s*slope
                phi=max(0,min(2*psi,4*(s-1-eta)/eta,4*(2-eta-s)/eta,2*(s+H*r)))
                carry=star*2*s
                d=max(0,2*(s+H*r))
                assert min(gamma*phi,carry,d)==gamma*phi
                assert min(2*s,d)>=phi
                assert min(star*phi,carry,d)==star*phi
                wrong_site+=min(star*phi,lam*2*s)<star*phi
                if r<0:
                    continue
                ip=max(0,x-H*r)
                im=x
                # The stronger bound holds from slope zero upwards.
                bound=max(x,min(star*phi/2,y)) if 0<=slope<=T else x
                saved=min(bound,r) if 1<=max(s,r/T)<=2 else F(0)
                good=2*gamma<=slope<=T
                if good:
                    assert r>=y and ip==0 and saved==y
                    assert ip+im-saved<=x-y
                else:
                    assert ip+im-saved<=x-y+3*gamma*s
                checked+=1
assert wrong_site>0
print("Reflected rays, both boundary slopes and error allowances",checked)
print("Failed subtractions after moving the carry to the interpolated site",wrong_site)
