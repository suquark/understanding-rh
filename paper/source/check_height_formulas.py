"""Read the printed height argument and compare its linked constants.

No file is written. Pass the directory containing paper.tex as an argument.
The self-test introduces one error at a time into copies held in memory.
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Use Python without -O")
HERE = Path(__file__).resolve().parent
DEFAULT = HERE
FILES = ('profiles','fees', 'substitution', 'height-proof', 'grid-height', 'local-depth', 'catalogue', 'prefix', 'calibrate')


def compact(text):
    return re.sub(r'\s+|\\(?:bigl|bigr|Bigl|Bigr|left|right|quad|qquad)(?![a-zA-Z])|\\[,;!]', '', text)


class Reader:
    def __init__(self, data):
        self.n = 0
        self.matched=[]
        self.text = {key:compact(src) for key,src in data.items()}
        self.bad = []

    def at(self, key, pattern):
        """@ denotes a positive or zero rational as printed, # an integer."""
        regex = re.escape(compact(pattern)).replace('@', r'([0-9]+(?:/[0-9]+)?)').replace(r'\#', r'([0-9]+)')
        found = list(re.finditer(regex,self.text[key]))
        self.n += 1
        if len(found) != 1:
            raise ValueError(f"{key}.tex, expected one match, found {len(found)}: {pattern}")
        self.matched.append((key,found[0].group(0)))
        values = tuple(Q(x) for x in found[0].groups())
        return values[0] if len(values)==1 else values

    def equal(self, why, got, expected):
        if got != expected:
            self.bad.append(f"{why}: printed {got}, derived {expected}")


def read_constants(data):
    doc = Reader(data)
    at, eq = doc.at, doc.equal
    G, F, U, C = 'height-proof','grid-height','local-depth','catalogue'
    at('profiles',r'-a_t\prime(r)=\frac2{r^3}f(z)'.replace(r'\prime',"'"))
    at('profiles',r'\frac{f(2z)}{f(z)}=\frac{\cosh(2z)}{\cosh^4 z}\le1')
    at('profiles',r'\cosh^4 z-\cosh(2z)=(\cosh^2 z-1)^2')
    # A single letter goes into the replacement tree. Price counting is separate.
    cap,prod=at('fees',r'0\le p_i&\le u_i+@h,\qquad|p_i-p_j-p_k|\le@h')
    branch=at('fees',r'p_i&\le\max_{j\in D}(p_j+c_j)+@h')
    eq('one target at a time',(cap,prod,branch),(2,6,3))
    at('fees',r'N(p_1+h)+C_h,')
    at('fees',r'C_h=\sum_i\frac{L_i^2}{4h}')
    at('fees',r'\Phi(a)=h\sum_i a_i^2')
    at('fees',r'p_i=2ha_i')
    at('fees',r'\((N-k)(p_1+h)-jh-\Phi(a)\)')
    at('fees',r'\sum_i(a_i L_i-ha_i^2)\le C_h')
    at(G,r'dh\ge C_h')
    at(G,r'\lgz F_v(Z)\le b_v+i')
    at(G,r'c+\lambda i\le u')
    at(G,r'\sum_{v\in\mathcal P\cup\{\infty\}} b_v\le0')
    at(G,r'A^k=\sum_j Z_{k,j}')
    at(G,r'Z_{k,j}=[z^j]A_v(z)^k')
    at(G,r'\lgz F_v(Z_{k,j})\le k b_v+j')
    eq('integer degrees',at(G,r'\(2kB+@\)'),1)
    at(G,r'Z_{k,j}=\sum_{\rm leaves} Z\otimes Z_{k-1,j-i}')
    at(G,r'(u-\lambda i)+(k-1)u-\lambda(j-i)=ku-\lambda j')
    at(G,r'u_i=p(Y_i)(\log 2)/\lambda')
    at(G,r'r_i=\pi_v(Y_i)(\log 2)/\lambda-\log F_v(Y_i)')
    at(G,r'\eta=\lambda h/\log 2')
    margin=at(G,r'M=@\ceil{1/\lambda}')
    eq('reserve',margin,4)
    places=at(G,r'd\ge(M+@)(m+@)Q')
    eq('all places',places,(3,1))
    tree=at(G,r'\(d(r_1+@h)\)')
    eq('path costs',tree,2)
    eq('norm and sharing',at(G,r'p(Z\Delta^l)+\lambda\lgz F_v(Z)\le d(\pi_v(T)+@\eta)'),tree)
    at(G,r'a=\floor{\lgz\|A\|_1}')
    at(G,r'L=a+\floor{d/Q}')
    threshold=at(G,r'p(T)-\pi_v(T)\le\lambda k_v/d+@\eta')
    eq('loss on previous integer',threshold,tree+1)
    at(G,r'd\eta\ge\lambda')
    at(G,r'\le p(A)-\lambda k_v')
    at(G,r'j-1<p(A)\le j')
    at(G,r'v\in\mathcal P & M+2-k_v & \ceil{\lgz F_v(Z)}-b_v')
    at(G,r'\infty & M+2+a & -M-1')
    at(G,r'(m+1)(M+2)-\floor{d/Q}<0')
    eq('price slack',at(G,r'-\lambda(M+1)\le j-@'),margin)
    eq('input charge',at(G,r'c=j-@-\lambda i'),2)
    at(G,r'\(u=j-1\)')
    eq('total error',at(G,r'\le\lambda\lgz\|T\|_1+(@+@m)\eta'),(1,threshold))
    eq('local errors',at(G,r'\(@\eta,@\eta,@\eta\)'),(cap,prod,branch))
    at(G,r'\ceil{\lgz(n+1)}p(\Delta)')

    # One coordinate of the box per wire. Every long wire occurs K times.
    at(G,r'L_{i,w}=I_{b_i(w),b_i(w)+Kz_i}')
    at(G,r'\sum_w D(L_{i,w})\ge K\sum_w D(I_{i,w})')
    at(G,r'D(Y)=\sum_v(p(Y)-\pi_v(Y))')
    eq('line length',at(G,r'K=q^#'),2)
    at(G,r'T_*=\prod_{w\in B}(T_w^K\prod_{i=1}^s L_{i,w}^{\,q})')
    at(G,r'K\sum_{w\in B}(D(T_w)+q\sum_{i=1}^s D(I_{i,w}))')
    at(G,r'\le D(T_*)\le\lambda |B|(K\lgz\|T\|_1+qs)')
    at(G,r'\lambda(\lgz\|T\|_1+s/q)')
    at(F,r'\lambda\lgz\|\widehat Y_i\|_1\le b_0\tau/2')
    at(F,r'\widehat Y_i[b_0]&b_0(c_i+\tau)')
    at(F,r'I_{xy}&|x-y|+\lambda')
    at(F,r'X=\prod_{d=1}^a I_{-\omega_d,\omega_d}')
    sides=at(F,r'p(X)\ge D-1,\qquad D=@\sum_d R_d')
    eq('two sides',sides,2)
    at(F,r'X^h\sqsubseteq\{w\}')
    at(F,r'\mathrm{cost}(w)<h(D-1)')
    at(F,r'\lgz F_v(U)\le k b_v(w)+j')
    at(F,r'\xi_U\le k\,\mathrm{cost}(w)-\lambda(k\bar b(w)+j)')

    at(F,r'integer \(s>b_0\)')
    at(F,r'y/(s-b)')
    at(F,r'to \(x\) at fraction \(b/s\)')
    at(F,r'(y+bx)/s')
    at(F,r'p(Y_i)\le c_i+\tau')
    at(F,r't=2^b\ge2')
    at(F,r'g=t/2,t/4,\ldots,1')
    at(F,r"P'_x=\operatorname{mid}(P_x,P_{x+g v_d})")
    at(F,r"d_{P'}(x,x+g v_d)\le\tfrac12 d_P(x,x+2g v_d)")
    at(F,r'J=\{0,\ldots,t-1\}^a')
    at(F,r'z_j=\sum_{d=1}^a j_d v_d')
    at(F,r'P_{x+z_j}')
    at(F,r'd_P(x,x+v_d)\le |v_d|+\lambda/t')
    at(F,r'|\omega_d|>1')
    at(F,r'\omega_d=w_d+tv_d/2')
    at(F,r'|w_d+z|+|w_d-z|\le2\sqrt{|w_d|^2+|z|^2}')
    at(F,r'\le2|w_d|+1=2R_d-t|v_d|+1')
    both=at(F,r'@R_d-t|v_d|+@\lambda+@')
    eq('arms of a chain',both,(sides,sides,1))
    mean=at(F,r'\le (a(@\lambda+@)+1)/t')
    eq('mean signed discrepancy',mean,both[1:])
    extra=at(F,r'adds at most \(@a\lambda/t\)')
    eq('change to absolute discrepancy',extra,2)
    eq('one shift for the full list',at(F,r'a(@\lambda+@)/t<\eta'),(mean[0]+extra,mean[1]+1))
    at(F,r'\nu=\min(u,b_0\tau,\lambda)>0')
    at(F,r'hD/\nu')
    at(F,r'at most \(Fhk\) factors')
    at(F,r'\max(1,D/\nu)')
    at(U,r'2aM')
    at(U,r'uses \(H/h\) words')
    at(U,r's>b_0')
    first=at(U,r'(F+@a^#)\sigma<@')
    eq('supplies cost',first[:2],(sides,2))
    at(U,r'\rho<t_i\le\rho+\sigma')
    at(U,r's|\omega-z/s|<t_i\le sR_d-\omega\cdot z/R_d+\sigma')
    second=at(U,r'asD-@<Q<asD')
    at(U,r'm_i=\frac{rQ}{a t_i}')
    at(U,r'x_*=X^r')
    at(U,r'V=\{B_i^{m_i}\}_i')
    at(U,r'p(x_*)=rD>rQ/(as)\ge p(V)')
    budget=at(U,r'@\lambda(c+@ar+@)<rN')
    eq('ordinary entries',budget[1],2*sides)
    at(U,r'x_*^{hM}\sqsubseteq\left\{C_N\prod_i w_i\right\}^{r}')
    size=at(U,r'chM,@e')
    eq('first list',at(U,r'2^{\ell/(@e)}'),size)
    at(U,r'H=rN\ell')
    eq('extra terms',at(C,r'2^{l/(@e)}'),size)
    eq('block length',at(C,r'\(@^{@arl}\) output entries'),(2,sides))
    eq('active norm',at(C,r'@arl&v=\infty'),budget[1])
    shift=at(C,r'\chi=c+@ar+@')
    eq('form',shift,(budget[1],1))
    at(C,r'g=j+\ceil{\bar B+1+\chi l}')
    at(C,r'\(\sum_{\rm blocks}g>0\)')
    at(C,r'\(\sum g\le0\)')
    at(C,r'\(\sum g\ge0\)')
    lists=at(C,r'2^{\ell/(@e)}2^{\ell/(@e)}\big)\le2^{\ell/(@e)}')
    eq('lists and blocks',lists,(size,size,4))
    eq('room in list',1/lists[0]+1/lists[1]<1/lists[2],True)
    at(C,r'\lgz|z|_v<\sum_{\rm blocks}(B_v-\bar B)-\chi\ell')
    at(C,r'< -(m+1)\chi\ell+(c+4ar)\ell <0')
    at(C,r'H_l=rNl')
    shift_loss=at(C,r'\lambda(\chi+@)l')
    eq('two units for each block',budget[2],shift_loss+shift[1])
    margin=at(C,r'< H_l(D-@)')
    eq('block slack',margin,1-1/budget[0])
    at(C,r'\(rl\) pairs per direction')
    eq('joint connections',at(C,r'@aN(sR_d-R_d/a+\sigma)'),sides)
    eq('movement',at(C,r'H_l\big((as-1)D+@a^#\sigma\big)'),first[:2])
    eq('cost of terms',at(C,r'<H_l(asD-@)<H_l Q'),margin-first[2])
    eq('room in supply budget',second < margin-first[2],True)
    at(C,r'\sum_i n_i/m_i=\frac{a}{rQ}\sum_i n_i t_i\le l')
    at(C,r'1\le g-(j+\bar B+\chi l)<2')
    at(C,r'-\sum_{\rm blocks}(j+\bar B)\le(\chi+2)l')
    at(G,r'< p(A)-\lambda(k_v-1)-d\eta\le p(A)-\lambda k_v')
    at(F,r'\lgz F_v(U)\le k(b_v(w)-\bar b(w))+(k\bar b(w)+j)')
    at(C,r'b=\prod_i m_i')
    at(C,r'\(bn_i/m_i\)')
    at(C,r'The sums stay in \([-G,G)\)')
    at(C,r'at most \(2G\)')

    # Round the primitive rules. All coefficients of unknown prices are unchanged.
    site=at('calibrate',r'Each site moves by at most \(@/D\)')
    eq('one site',site,1)
    eq('wire endpoints',at('calibrate',r'wire error is at most \(@\log 2/D\)'),2*site)
    at('calibrate',r'D^{-1}|\log F_v(X)|')
    at('calibrate',r'D^{-1}\log\|T\|_1')
    at('calibrate',r'\theta=\lambda/\lambda\prime'.replace(r'\prime',"'"))
    at('calibrate',r'P_v=\theta P\prime_v'.replace(r'\prime',"'"))
    at('calibrate',r'|\mathcal P|(1-\theta)\mathcal H\prime(T)'.replace(r'\prime',"'"))
    at('calibrate',r'0\le1-\theta\le1/(D\lambda)')
    at('prefix',r'Round just those requests')
    if 'residues' in data:
        at('residues',r'\lambda=arB')
        at('residues',r'arW(S)\log2-arB\log v\le0')
        at('residues',r'B\log 2/r<\epsilon')
    return doc


def self_test(data):
    baseline=read_constants(data)
    for key,expr in baseline.matched:
        # Each printed identity must fail after altering its first integer
        # or deleting a sign, and the original source remains unchanged.
        changed,n=re.subn(r'\d+',lambda x:str(int(x[0])+1),expr,count=1)
        if not n:
            changed=re.sub(r'[-+*/=]',"?",expr,count=1)
        if changed==expr:
            changed=expr[0]+'?'+expr[1:]
        test={**baseline.text,key:baseline.text[key].replace(expr,changed,1)}
        try:
            result=read_constants(test)
        except ValueError:
            continue
        assert result.bad,(key,expr)
    print(f"Rejected all {len(baseline.matched)} single changes in memory.")


def column_checks():
    """The order on unused columns never changes. Check one representative per ordering."""
    from itertools import product, permutations
    from math import factorial
    count=edge=ends=0
    for a,N in [(1,2),(2,2),(1,4),(2,3),(3,2)]:
        n=a*N
        directions=tuple(range(a))
        def make(positions,order):
            rows=[]
            for d,p in enumerate(positions):
                j=1+d*(N-1)
                rows.append(order[j:j+p]+order[:1]+order[j+p:j+N-1])
            return (tuple(rows),positions)
        cells={make(pos,choice) for pos in product(range(N),repeat=a)
               for choice in permutations(range(n),n-a+1)}
        assert len(cells)==N**a*factorial(n)//factorial(a-1)
        count+=len(cells)
        def move(cell,d,step):
            rows,marks=cell
            j=marks[d]+step
            assert j in range(N)
            new=rows[d][j]
            changed=tuple(row if i==d else row[:k]+(new,)+row[k+1:]
                          for i,(row,k) in enumerate(zip(rows,marks)))
            return (changed,marks[:d]+(j,)+marks[d+1:])
        def placement(cell,z):
            # Opposite sites use opposite nonzero numbers.
            values=[0]*n
            rows,marks=cell
            for d,(row,j) in enumerate(zip(rows,marks)):
                for i,k in enumerate(row):
                    values[k]=(d+1 if i<j else -d-1 if j<i else z)
            return tuple(values)
        if a==N==2:
            c=(((0,1),(0,2)),(0,0))
            assert move(c,0,1)==(((0,1),(1,2)),(1,0))
            assert placement(c,1)==placement(move(c,0,1),-1)==(1,-1,-2,0)
        for d in directions:
            seen=set()
            for start in cells:
                if start[1][d]!=0:continue
                cell=start
                for k in range(N):
                    assert cell in cells and cell not in seen and cell[1][d]==k
                    seen.add(cell)
                    if k+1==N:break
                    nxt=move(cell,d,1)
                    assert move(nxt,d,-1)==cell
                    assert placement(cell,d+1)==placement(nxt,-d-1)
                    cell=nxt
                    edge+=1
                A,C=placement(start,-d-1),placement(cell,d+1)
                assert sum(x!=y for x,y in zip(A,C))==N
                assert all(x==y or (x==-d-1 and y==d+1) for x,y in zip(A,C))
                assert sum(C)-sum(A)==2*N*(d+1)
                ends+=1
            assert seen==cells
    print("Marked arrays, joined ends, lines", count,edge,ends)


def fixed_blocks():
    """Count full blocks after N and the finite word list are fixed."""
    from random import Random
    rng=Random(2141)
    for n,r,M,e in [(2,1,2,1),(4,3,5,3),(3,4,48,2)]:
        K=2**20
        # P(K)=(K+1)^4, so this works without evaluating enormous powers.
        assert 4*K.bit_length()*r*n*M*4*e<=K
        for _ in range(120):
            k=rng.randrange(1,6*K)
            full=tail=0
            for __ in range(n*M):
                left=k*r
                for j in range(5):
                    many=rng.randrange(left+1) if j!=4 else left
                    left-=many
                    full+=many//K
                    tail+=int(bool(many%K))
            assert full*K<=r*n*M*k and tail<=n*M*5
            assert full*4*K.bit_length()*4*e<=k
    print('Verified the two counts of fixed blocks and tails for 360 choices.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',nargs='?',type=Path,default=DEFAULT)
    parser.add_argument('--self-test',action='store_true')
    args = parser.parse_args()
    data = {key:(args.source/(key+'.tex')).read_text() for key in FILES}
    if (args.source/'residues.tex').is_file():
        data['residues'] = (args.source/'residues.tex').read_text()
    doc = read_constants(data)
    print(f"Height checks. {doc.n} linked expressions, {len(doc.bad)} inconsistent relations")
    for message in doc.bad:
        print(message)
    if doc.bad:
        sys.exit(1)
    self_test(data)
    column_checks()
    fixed_blocks()


if __name__=='__main__':
    main()

# The shortcut from 0 to 2 preserves every unit step. Their deficits
# need not detect the defect of the entire original segment.
def whole_segments():
    def d(x,y):
        return min(abs(x-y),abs(x)+1+abs(y-2),abs(x-2)+1+abs(y))
    assert d(0,1)==d(1,2)==d(0,2)==1
    tested=0
    for gap in range(1,9):
        for x in range(-8,3):
            for size in range(1,gap+1):
                for n in range(1,12):
                    deficit=sum(size-d(x+i*gap,x+i*gap+size) for i in range(n))
                    hi=x+(n-1)*gap+size
                    assert 0<=deficit<=hi-x-d(x,hi)<=1
                    tested+=1
    print("Disjoint translates of original segments",tested)
whole_segments()

def verify_bisections():
    from itertools import product
    for a,b in [(1,7),(2,5),(3,3),(4,2)]:
        t=2**b
        shifts={(0,)*a}
        def advance(x,d,g):return x[:d]+(x[d]+g,)+x[d+1:]
        for d in range(a):
            for k in reversed(range(b)):
                g=2**k
                for x in shifts:
                    pair=(x,advance(x,d,g))
                    y=advance(x,d,g)
                    rev=(advance(y,d,g),y)
                    assert pair[1]==rev[1]
                    assert advance(pair[0],d,2*g)==rev[0]
                shifted={advance(x,d,g) for x in shifts}
                assert not shifts.intersection(shifted)
                shifts.update(shifted)
        assert shifts==set(product(range(t),repeat=a))
    print('Dyadic translation support and midpoint alignments verified')


verify_bisections()

def check_grades():
    """Test exact grouping, independently summing all words of a given price."""
    from collections import defaultdict
    from itertools import product
    from math import prod
    from fractions import Fraction as F
    for scale in (F(1,5),F(1,2),F(1),F(5,3)):
        for m in (1,2,4):
            for Q0 in (1,3,33):
                M=4*(-(-1//scale))
                d=(M+3)*(m+1)*Q0
                assert scale*M>=4 and (m+1)*(M+2)-d//Q0<0
    checked=0
    for leaves in (
        ((2,-1),(3,1),(7,-1)), ((1,0),(-1,0),(5,3)),
        ((5,-2),(7,1),(11,2)), ((0,5),(7,1),(4,-2))):
        prices={i:F(12)-F(i,3) for z,i in leaves}
        f={0:1}
        for k in range(1,7):
            exact=defaultdict(int)
            for w in product(leaves,repeat=k):
                i=sum(e for z,e in w)
                assert sum(prices[e] for z,e in w)==12*k-F(i,3)
                exact[i]+=prod(z for z,e in w)
            g={j:sum(z*f.get(j-i,0) for z,i in leaves) for j in exact}
            assert exact==g and sum(g.values())==sum(z for z,i in leaves)**k
            assert len(g)<=2*k*max(abs(i) for z,i in leaves)+1
            checked+=len(g);f=g
    print("Power coefficients grouped by total exponent",checked)

def check_short_products():
    """Find a proper nonnegative cut without permuting the test entries."""
    from itertools import combinations_with_replacement
    checked=0
    for G in (1,2,3):
        for k in range(1,2*G+4):
            for v in combinations_with_replacement(range(-G,G+1),k):
                total=sum(v)
                if total<0 or k<=2*G:continue
                if total>=G:
                    i=next(i for i,x in enumerate(v) if x>=0)
                    assert 0<=v[i]<=total
                else:
                    inside=set(range(k));q=total;seen={}
                    while q not in seen:
                        assert -G<=q<G and inside
                        seen[q]=set(inside)
                        i=next(i for i in inside if (v[i]>=0)==(q>=0))
                        q-=v[i];inside.remove(i)
                    part=seen[q]-inside
                    assert 0<len(part)<k and sum(v[i] for i in part)==0
                checked+=1
    print("Bounded integer products split at nonnegative sums",checked)

def verify_whole_columns():
    from fractions import Fraction as F
    from itertools import product
    from math import prod
    checked=0
    for sizes in ((2,3),(3,4,5),(1,5,6)):
        b=prod(sizes)
        rows=list(product(range(5),repeat=len(sizes)))
        def cost(row):
            return sum(F(n,m) for n,m in zip(row,sizes))
        for a,x in enumerate(rows):
            for y in rows[a:]:
                l=-(-(cost(x)+cost(y))//2)
                chosen=min((x,y),key=cost)
                groups=[b*n//m for n,m in zip(chosen,sizes)]
                assert sum(groups)<=b*l
                assert all(k*m==b*n for n,m,k in zip(chosen,sizes,groups))
                checked+=1
    assert min(0,9)+min(9,0)==0<min(0+9,9+0)
    print("One column supplies each full product",checked)
check_grades()
check_short_products()


def check_block_sign():
    from itertools import product
    from math import ceil
    # The same blocks occur at each place, whereas the retained terms can vary.
    # Force nonintegral means, cancellation between blocks and exact rounding.
    categories=set()
    for c,a,r in [(1,1,1),(2,1,3),(2,3,2)]:
        chi=c+4*a*r+1
        for data in [((1,(0,4)),(2,(2,1))),((1,(3,-2,4)),(3,(1,0,-4)),(2,(0,0,0)))]:
            length=sum(l for l,_ in data)
            means=[Q(sum(B),len(B)) for _,B in data]
            centre=[sum(Q(B[v])-b for b,(_,B) in zip(means,data)) for v in range(len(data[0][1]))]
            assert sum(centre)==0
            levels=[b+1+chi*l for b,(l,_) in zip(means,data)]
            for chosen in product(range(-3,4),repeat=len(data)):
                exps=[g-ceil(t) for g,t in zip(chosen,levels)]
                shift=sum(Q(j)+b for j,b in zip(exps,means))
                assert len(data)<=sum(chosen)-shift-chi*length<2*len(data)
                categories.add((sum(chosen)>0)-(sum(chosen)<0))
                if sum(chosen)<=0:
                    assert shift < -chi*length
                    assert sum(v-chi*length for v in centre)+(c+4*a*r)*length < 0
                if sum(chosen)>=0:
                    assert -shift <= (chi+2)*length
    assert categories=={-1,0,1}
    print('Both implications of the block rounding inequalities checked.')

check_block_sign()

def verify_binary_products():
    from fractions import Fraction as R
    from itertools import product
    from random import Random
    rng=Random(916)
    # One arbitrary binary map may jointly mix indices from all blocks.
    B=((-1,4),(5,-3))
    checked=0
    for k in range(1,7):
        ids=list(product([0,1],repeat=k))
        mask=[[rng.randrange(2) for v in ids] for w in ids]
        y=[rng.randrange(-5,6) for u in ids]
        entries=[]
        for a in ids:
            row=[]
            for b in ids:
                score=1
                for i,j in zip(a,b):
                    score*=B[i][j]
                row.append(score)
            entries.append(row)
        final=[[sum(mask[u][w]*entries[w][v] for w in range(len(ids)))
                for v in range(len(ids))] for u in range(len(ids))]
        assert max(abs(c) for row in final for c in row)<=10**k
        cur=[R(sum(row[j]*y[j] for j in range(len(ids))),7**k) for row in entries]
        image=[sum(s*t for s,t in zip(row,cur)) for row in mask]
        result=[R(0)]*len(ids)
        for digit in range((10**k).bit_length()):
            for sign in (-1,1):
                beta=R(sign*2**digit,7**k)
                for i,row in enumerate(final):
                    result[i]+=beta*sum(z for c,z in zip(row,y)
                                      if sign*c>0 and (abs(c)>>digit)&1)
        assert image==result
        checked+=len(ids)**2
    print('Entries checked after rational tensor powers and arbitrary binary maps',checked)

def unbounded_example():
    from itertools import combinations_with_replacement
    checked=0
    for D,r in [(2,1),(4,1),(8,2)]:
        if 2**D<=(D+1)**r:continue
        for family in combinations_with_replacement(range(2**D),r):
            seen={}
            for mask in range(2**D):
                key=tuple(bin(mask&z).count('1') for z in family)
                if key not in seen:
                    seen[key]=mask
                    continue
                old=seen[key]
                f=[((mask>>j)&1)-((old>>j)&1) for j in range(D)]
                assert all(sum(x*((z>>j)&1) for j,x in enumerate(f))==0 for z in family)
                assert sum(x*2**j for j,x in enumerate(f))==mask-old!=0
                checked+=1
                break
            else:
                raise AssertionError((D,r,family))
    print('Families separated by height-zero forms in the unrestricted example',checked)

verify_whole_columns()
verify_binary_products()
unbounded_example()


# Round the two arms separately. Test zero displacement as well.
from fractions import Fraction as _Q
from math import ceil as _ceil
for a in (1,4,12):
    for lam in (_Q(0),_Q(1,3),_Q(7,2)):
        for u in (_Q(3),_Q(21,4),_Q(17,3)):
            for z in (_Q(0),_Q(1,5),_Q(3,2)):
                for r in (_Q(0),_Q(1,2),_Q(2,3)):
                    l=(2*u+1)*r
                    p1=_ceil(l)+lam
                    p2=_ceil(2*u+1-l)+lam
                    b=_ceil(2*u)+2*lam+3
                    assert p1+p2<=b<=2*u+2*lam+4
                gamma=a*z-_Q(1,7)
                t=2
                while a*(2*lam+4)+2>=t*(a*z-gamma):t*=2
                assert a*(2*u+t*z)-1>=t*gamma+a*b
print("Two rounded connecting lengths and the common translation checked.")
