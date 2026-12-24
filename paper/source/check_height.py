"""Exact checks for branch counts, supply lengths, local prices and contracted wires."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import product, combinations
from math import ceil, floor, comb

def local():
    """Legal exchanges for X=diag(1,2) on two sites at distance 1.

    The first four letters are X, X^2, 2X and (2X)^2. Keep the products
    XD and (2X)D as separate letters, with D the common bit. The branch
    rule uses their actual prices, without pricing D in advance.
    Use v=2, lambda=1 and h=1/Q. The integer unit in this test is h.
    """
    count=closed=0
    for Q in (1,3,4):
        beta=(0,0,-Q,-2*Q,0,-Q)
        cap=(Q,2*Q,Q,2*Q,2*Q,2*Q)
        rules=[(2,(4,4)),(3,(1,)),(0,(5,4))]
        def phi(a): return sum(x*x for x in a)
        # For the first four coordinates above their caps it is enough
        # to check the decrease on removing one copy of the letter.
        for head in product(range(9),repeat=4):
            if any(2*x>=c+2 for x,c in zip(head,cap)):
                for x,c in zip(head,cap):
                    if 2*x>=c+2: assert c+(x-1)**2-x*x<=-1
                count+=1
                continue
            for tail in product(range(9),repeat=2):
                a=head+tail
                count+=1
                r=[2*x for x in a]
                def change(remove,add):
                    b=list(a)
                    for i in remove:b[i]=max(0,b[i]-1)
                    for i in add:b[i]+=1
                    return phi(b)-phi(a)
                assert all(change((i,),())<=1-r[i] for i in (4,5))
                if any(r[i]>=cap[i]+2 for i in (4,5)):continue
                assert all(0<=x<c+2 for x,c in zip(r,cap))
                pi=[u+x for u,x in zip(beta,r)]
                done=False
                for i,t in [(1,0),(3,2)]:
                    if pi[i]>=2*pi[t]+6:
                        assert change((i,),(t,t))<=-1
                        done=True
                    elif 2*pi[t]>=pi[i]+6:
                        assert change((t,t),(i,))<=-1
                        done=True
                for i,src in rules:
                    assert max(beta[j]-beta[i] for j in src)>=0
                    if pi[i]>=max(pi[j] for j in src)+3:
                        for j in src:
                            assert change((i,),(j,))+beta[j]-beta[i]<=-1
                        done=True
                if not done:closed+=1
    assert closed
    return count,closed


@lru_cache(maxsize=4096)
def prime_norm(x, p):
    if x == 0:
        return F(0)
    x = F(x)
    norm = F(1)
    while x.numerator % p == 0:
        x /= p
        norm /= p
    while x.denominator % p == 0:
        x *= p
        norm *= p
    return norm


# Supplementary check of an integer offset calculation, separate from the branch count proof.
def check_grade_table():
    # Append r independent copies of T. At each copy insert a vector V,
    # use the two-term decomposition of T and remove V. Read the full
    # concatenated tree backwards, storing a table of integer offsets.
    # Arithmetic is exact, including the inverse of the selected entry.
    T=(16,9)
    def tensor(a,b):
        return tuple(x*y for x in a for y in b)
    def tensors(xs):
        a=(F(1),)
        for b in xs:
            a=tensor(a,b)
        return a
    def add(table,l,data):
        previous=table.get(l,(0,)*len(data))
        assert len(previous)==len(data)
        table[l]=tuple(x+y for x,y in zip(previous,data))
    def total(table):
        return tuple(map(sum,zip(*table.values())))
    def rank(a):
        return sum(x!=0 for x in a)
    checks=Counter()
    for v in (2,3):
        def norm(a):
            return max(prime_norm(x,v) for x in a)
        def score(a,l):
            return rank(a)*F(v)**l
        def verify(table,actual,b,bill):
            assert total(table)==actual
            assert norm(actual)==F(v)**b
            for l,a in table.items():
                assert norm(a)<=F(v)**(b+l)
                # lambda=1 and the geometric price is log_2(rank).
                # bill is 2 to the power of the maximum path cost.
                assert score(a,l)<=bill
                checks['node entries']+=1
        for split in [((16,0),(0,9)),((18,0),(-2,9)),
                      ((32,27),(-16,-18)),((10,10),(6,-1))]:
            assert tuple(map(sum,zip(*split)))==T
            def offset(a):
                return next(i for i in range(-8,9) if F(v)**i==norm(a))
            shifts=tuple(map(offset,split))
            assert max(shifts)>=0
            for r in range(1,7):
                def read(xs,b):
                    k=len(xs)
                    full=tensors(xs+(T,)*(r-k))
                    if k==r:
                        # Leave all surviving factors at a joint leaf.
                        verify({0:full},full,b,rank(full))
                        return {0:full},rank(full)
                    q=(-2,1,-1,2)[k%4]
                    t=F(v)**(-q)
                    vect=(t,t*v)
                    assert norm(vect)==F(v)**q
                    result={}
                    bill=0
                    for term,d in zip(split,shifts):
                        child,fee=read(xs+(term,),b+d)
                        restored={l:tensor(row,vect) for l,row in child.items()}
                        true_child=tensors(xs+(term,)+(T,)*(r-k-1)+(vect,))
                        verify(restored,true_child,b+d+q,fee*2)
                        for l,row in restored.items():
                            add(result,l+d,row)
                        bill=max(bill,2*F(v)**d*fee*2)
                    verify(result,tensor(full,vect),b+q,bill)
                    table={l:tuple(x/t for x in row[::2]) for l,row in result.items()}
                    verify(table,full,b,bill)
                    return table,bill
                root,bill=read((),0)
                direct={}
                for path in product(range(2),repeat=r):
                    add(direct,sum(shifts[i] for i in path),tensors(tuple(split[i] for i in path)))
                assert direct==root
                if split[0]==(16,0) and v==2 and r==2:
                    assert root[-4]==(0,144,144,0)
                for k_v in (-3,0,2):
                    graded={l-r*k_v:val for l,val in root.items()}
                    D1=abs(k_v)+max(map(abs,shifts))
                    assert total(graded)==tensors((T,)*r)
                    for j,a in graded.items():
                        assert abs(j)<=r*D1
                        assert norm(a)<=F(v)**(r*k_v+j)
                        assert score(a,j)<=bill*F(v)**(-r*k_v)
                        checks['root grade entries']+=1
                checks['trees']+=1
    print('Separate integer offset test',dict(checks))


# Test the minimal compatible bounds on two small finite systems.
def check_upper_bounds():
    # Two wire prices 1 and sqrt(2), and a singleton of price zero.
    # Store a rational margin with the finite witness for each rejection.
    from math import isqrt
    total=Counter()
    for n in (2,3,4,5,8,12):
        squared=(1,2,0)
        h=F(1,n)
        box=product(*(range(n*top+1) for top in (1,2,0)))
        rejected={}
        for u in sorted(box,key=lambda x:(sum(x),x)):
            cap=tuple(x*h for x in u)
            for i,x in enumerate(u):
                if not x:continue
                pred=tuple(k-(i==j) for j,k in enumerate(u))
                assert sum(pred)==sum(u)-1
                j,low,eta=rejected[pred]
                assert low>h*pred[j]+eta and low**2<=squared[j]
                total['predecessor uses']+=1
            if all(c*c>=v for c,v in zip(cap,squared)):
                assert u==(n,isqrt(2*n*n)+1,0)
                for i,c in enumerate(cap):
                    if c:
                        pred=tuple(k-(i==j) for j,k in enumerate(u))
                        j,low,eta=rejected[pred]
                        assert i==j and c-h+eta<low<=c
                    else:
                        assert c-h<=0
                    total['forced lower bounds']+=1
                total['first exact fits']+=1
                break
            step=1
            while u not in rejected:
                for j,v in enumerate(squared):
                    low=F(isqrt(v*step*step),step)
                    if low>cap[j]:
                        rejected[u]=j,low,(low-cap[j])/2
                        break
                step*=2
            total['finite rejections']+=1
        else:
            raise AssertionError('upper bounds exhausted')
    print('Finite predecessor exclusions',dict(total))


def check_exclusion_margin():
    # A finite row example. T is column 0. The zero cap in column 2
    # must also be preserved. At the predecessor, different rows fail
    # different bounds. Enlarging the other caps by h would lose the gap.
    def fits(row,bounds):
        return all(x<=y for x,y in zip(row,bounds))
    results=Counter()
    for h in (F(1,2),F(1,4),F(1,7)):
        c=(4*h,3*h,F(0))
        u=c[0]-h
        pred=(u,)+c[1:]
        eta=h/4
        rows=(c,(u,c[1]+2*eta,F(0)),(u,c[1],2*eta))
        assert fits(rows[0],c)
        assert not any(fits(row,tuple(x+eta for x in pred)) for row in rows)
        assert all(fits(row,(u,c[1]+h,h)) for row in rows[1:])
        for m,lam in product((1,2,4),(F(1,3),F(3,2))):
            # Long inputs use integral multiples. Include the scalar 1/4,
            # whose multiple 1 needs no ordinary correction at all.
            sizes=(13,3,1)
            delta=eta/16
            def pays(b):
                rate=b*delta/(2*lam)
                return all(size**rate.denominator<=2**rate.numerator
                           for size in sizes)
            b=1
            while not pays(b):b+=1
            assert b==1 or not pays(b-1)
            relaxed=tuple(x+2*delta for x in pred)
            for row in rows:
                assert not fits(row,relaxed)
                results['excluded enlarged rows']+=1
            for cap,size in zip(c,sizes):
                allowance=F(m*b*delta,2*lam)
                assert size**allowance.denominator<=2**allowance.numerator
                assert (b*(cap+delta))/b+delta<=cap+eta
                results['long inputs']+=1
                results['zero caps']+=cap==0
    assert results['zero caps']>0
    print('Predecessor margins',dict(results))


def check_joint_budget():
    counts=Counter()
    for h,m,lam in product((F(1,2),F(1,7)),(1,2,4),(F(1,3),F(1))):
        # T is the scalar 4. The first prime is 2. Offsets represent
        # approximate local readings in excess of their exact lower bound.
        size=2*lam
        beta=(-size,)+(F(0),)*(m-1)
        for cap in (0,h,2*h,3*h,4*h,6*h):
            for rate in (F(0),cap-3*h,cap-2*h,cap-h,cap,cap+2*h):
                if not 0<=rate<=cap+2*h: continue
                pi=[x+rate for x in beta]
                left=size+sum(x+2*h for x in pi)
                assert left>=2*m*h
                if left<=m*(cap-h):
                    assert cap-h>0
                    for d in (1,3,5):
                        u=d*(cap-h)
                        goals=[d*(x+2*h) for x in pi]
                        assert d*left==d*size+sum(goals)<=m*u
                        counts['common batch sizes']+=1
                    counts['ties']+=left==m*(cap-h)
                    counts['exclusions']+=1
                else:
                    assert m*cap-sum(pi)<size+3*m*h
                    counts['height tests']+=1
    for a,m,q,M,lam in product((2,3),(1,2,4),(1,2,3),(0,1,3),(F(1,3),F(1))):
        # Test admissible deficit vectors for the elementary implication.
        # The unit is one bit, and the target log mass is 2.
        K=q*q
        cells=K**a
        J=2*M*K**(a-1)
        total=lam*(2*cells+q*J)
        average=lam*(2+F(2*M,q))
        assert total==cells*average
        for seed in range(3):
            weights=[[(x+1+seed*(1+k))%5+1 for k in range((M+1)*m)] for x in range(cells)]
            unit=total/sum(sum(row) for row in weights)
            charges=[]
            for row in weights:
                goal=sum(row[:m])*unit
                edges=[w*unit/q for w in row[m:]]
                charges.append((goal+q*sum(edges),goal,edges))
            assert sum(x[0] for x in charges)==total
            cost,goal,edges=min(charges,key=lambda x:x[0])
            assert goal<=cost<=average
            assert all(0<=z<=average/q for z in edges)
            counts['one cell for all primes and wires']+=1
    # A unit wire and one prime with all local readings zero.
    # The genuine target mass pays exactly one bit. Charging zero bits fails.
    assert 0-1+1==0 and 0-1<0
    assert min(counts.values())>0
    print('Height rule and selection at a common shift',dict(counts))


def check_log_sign():
    # Compare rational multiples of logs without evaluating a real logarithm.
    # Check the branches at non-dyadic primes and at both signs of a valuation.
    from math import prod,lcm
    count=Counter()
    for places,T,lam,h in product(((2,),(2,3),(3,5,7)),((16,9),(1,0),(12,18)),
                                  (F(1,3),F(3,2)),(F(1,4),F(1,9))):
        m=len(places)
        size=sum(abs(t) for t in T)
        norms=[max(prime_norm(x,v) for x in T) for v in places]
        assert size*prod(norms)>=1
        for top in (0,1,2,3,4,8,12,17,25,41,96):
            cap=top*h
            for rates in ([0]*m,[i*h for i in range(m)],[h*F(9,10)]*m):
                rhs=m*(cap-h)
                rest=[x+2*h for x in rates]
                D=lcm(lam.denominator,rhs.denominator,*(x.denominator for x in rest))
                exact=F(size)**int(D*lam)
                for norm,c in zip(norms,rest):
                    exact*=norm**int(D*lam)*F(2)**int(D*c)
                boundary=F(2)**int(D*rhs)
                pooled=(size*prod(norms))**int(D*lam)*F(2)**int(D*(sum(rest)-rhs))
                assert (exact<boundary)==(pooled<1)
                assert (exact==boundary)==(pooled==1)
                if exact<boundary:assert cap>h
                count['strict drops']+=exact<boundary
                count['ties']+=exact==boundary
                count['keep']+=exact>boundary
        for v in places:
            for exponent,a in product(range(-3,4),range(-4,5)):
                # a*h + lambda*exponent*log2(v), compared with zero.
                den=lcm(h.denominator,lam.denominator)
                p,q=int(den*a*h),int(den*exponent*lam)
                left=2**max(p,0)*v**max(q,0)
                right=2**max(-p,0)*v**max(-q,0)
                assert F(left,right)==F(2)**p*F(v)**q
                count['signed comparisons']+=1
    assert all(count[tag] for tag in ('strict drops','ties','keep'))
    print('Integer power comparisons',dict(count))


def check_single_target():
    # Run the actual transfer and removal rules on a single letter, z=1.
    # Scale prices by 1/h. The operation limit is positive even at cap zero.
    counts=Counter()
    for Q in (1,2,3,4,7):
        for u in (0,1,Q,Q+1,2*Q):
            C=F(u**2,4)
            n=max(1,ceil(C))
            limit=max(1,u)
            a,k,j,paid,best=0,n,0,0,0
            while k and j<n*limit:
                counts['states']+=1
                r=2*a
                if r>=u+2:
                    a-=1
                    assert r-2>=u
                    paid+=u
                else:
                    best=max(best,r)
                    assert (a+1)**2-a*a==r+1
                    a+=1
                    k-=1
                    continue
                j+=1
            assert 0<=best<=u+2 and k*u<=j
            assert paid+(k+a)*u<=n*(best+1)+C<=n*(best+2)
            counts['zero caps']+=u==0
            counts['reached operation limit']+=j==n*limit
            # Strict inequality in the exclusion on translates, even at ties.
            ell0=floor(C/2)+1
            L0=5*Q
            assert 2*ell0>C and 2*(ell0-1)<=C
            assert ell0*(L0-2)+C<ell0*L0
    # With just one letter all n transfers finish before the cutoff.
    # Check both product directions, including a repeated or absent letter.
    assert counts['states'] and counts['zero caps'] and not counts['reached operation limit']
    for a in product(range(6),repeat=3):
        for i,j,k in product(range(3),repeat=3):
            for forward in (True,False):
                pop,push=((i,),(j,k)) if forward else ((j,k),(i,))
                b=list(a)
                missing=0
                for x in pop:
                    missing+=int(b[x]==0)
                    b[x]=max(0,b[x]-1)
                for x in push:b[x]+=1
                linear=2*(sum(a[x] for x in push)-sum(a[x] for x in pop))
                drop=sum(y*y-x*x for x,y in zip(a,b))
                assert drop<=linear+5
                counts['product steps']+=1
                if linear<=-6:
                    assert drop<=-1
                    counts['missing on failure']+=int(missing>0)
    assert counts['missing on failure']>0
    print('Single-target replacement tree',dict(counts))


def check_cube():
    # One wire joins the first two sites. Keep two independent copies of
    # the wire at each cell. Join first, then reorder all endpoint indices.
    m,s,q=3,3,2
    v=[(5,3),(-1,0),(3,0)]
    for b in (1,2):
        N,J=s*b,(s*b)**(m-1)
        grid=set(product(range(N),repeat=m))
        chains=[]
        for x,y,z in sorted(grid):
            if (x-1,y+1,z) in grid:
                continue
            chain=[]
            while (x,y,z) in grid:
                chain.append((x,y,z))
                x,y=x+1,y-1
            chains.append(chain)
        if b==1:
            drawn=[(0,2,1),(1,1,1),(2,0,1)]
            assert drawn in chains
            vertices=[(x,y+1,z) for x,y,z in drawn]+[(3,0,1)]
            assert vertices==[(k,3-k,1) for k in range(4)]
            placement=lambda a:tuple(sum(t*w[k] for t,w in zip(a,v))/F(N) for k in (0,1))
            assert [placement(a) for a in vertices]==[(2*k,k) for k in range(4)]
        assert sum(map(len,chains))==len(grid)==N*J
        assert len(chains)==N**m-(N-1)**2*N**(m-2)<=2*J
        norm_one=1
        collapsed=0
        for chain in chains:
            left=chain[0][0]//b,(chain[0][1]+1)//b
            right=(chain[-1][0]+1)//b,chain[-1][1]//b
            output=Counter()
            for rows in product(product(range(2),repeat=q),repeat=len(chain)):
                if all(row==rows[0] for row in rows):
                    output[rows[0],rows[-1]]+=1
            assert len(output)==2**q and max(output.values())==1
            if left==right: collapsed+=1
            norm_one*=sum(output.values())
        # One empty chain at each third-coordinate value. Every endpoint
        # still has two bit indices. No contraction at the rounded site.
        assert collapsed==(b-1)*N
        assert len(chains)+N==2*J
        norm_one*=2**(q*N)
        assert norm_one==2**(2*q*J)
        print('Joined grid, all chains, one-norm exponent',N*J,2*J,2*q*J)


def mm(A,B):
    return tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2)) for i in range(2) for j in range(2))


def check_coefficients():
    # At v=2 each factor is B_i + z^-1 C_i with B_i+C_i=I,
    # where C_i is even. Contracting a word is matrix multiplication.
    I = (1,0,0,1)
    patterns = [(1,2,-3,1), (1,0,4,2), (0,-2,1,-1), (-1,2,4,1)]
    count = 0
    for length in range(1,10):
        total = [0]*4
        for word in product(range(2), repeat=length):
            mat = I
            for i,b in enumerate(word):
                c = tuple(2*x for x in patterns[i%len(patterns)])
                value = c if b else tuple(x-y for x,y in zip(I,c))
                mat = mm(mat,value)
            assert all(x%(2**sum(word))==0 for x in mat)
            for i,x in enumerate(mat):
                total[i] += x
            count += 1
        assert tuple(total)==I
    print('Contracted words and prime norms',count)



def permute_slots(values,bits):
    marked=iter(values[:sum(bits)])
    other=iter(values[sum(bits):])
    return tuple(next(marked) if bit else next(other) for bit in bits)


def check_overlap():
    # The rule outputs a diagonal on sites 1,2. B is a wire on sites 1,3.
    # An incoming selector diagonal on 1,2 may have been split into the
    # all-ones matrix minus its off-diagonal part. Each linear map must
    # act on these two terms without assuming equality of the two bits.
    totals=Counter()
    for m in range(1,5):
        words=list(product((0,1),repeat=m))
        expected=Counter()
        actual=Counter()
        crossed=Counter()
        for x,y in product(words,repeat=2):
            expected[(x,y),x,y]=16**sum(x)*9**(m-sum(x))
        for j in range(m+1):
            ordered=(1,)*j+(0,)*(m-j)
            value=16**j*9**(m-j)
            for left,right in product(words,repeat=2):
                if sum(left)!=j or sum(right)!=j:
                    continue
                # Tensor product of (all ones - off-diagonal) at m slots.
                # Sum over the choices after acting by the local permutations.
                a=permute_slots(ordered,left)
                b=permute_slots(ordered,right)
                for y in words:
                    for choices in words:
                        if any(flag and u==v for flag,u,v in zip(choices,left,right)):
                            continue
                        c=(-1)**sum(choices)*value
                        actual[(a,y),b,y]+=c
                        crossed[(a,permute_slots(y,left)),b,y]+=c
                        totals['individual images']+=1
                        totals['off-diagonal images']+=left!=right
        assert {key:t for key,t in actual.items() if t}==dict(expected)
        if m>1:
            assert {key:t for key,t in crossed.items() if t}!=dict(expected)
            totals['detected spectator permutations']+=1
        totals['matching output entries']+=len(expected)
    print('Support and untouched factors',dict(totals))


def check_tree_payments():
    # The parent replaces diag(16,9) by 16 E_00 or 9 E_11, each with a
    # fresh bit. The 16 branch is split once more, with its first bit still
    # present in the output. Count all choices of both branch numbers.
    def norm(x,p):
        if not x:
            return F(0)
        x=F(x)
        u=F(1)
        while x.numerator%p==0:
            x/=p
            u/=p
        while x.denominator%p==0:
            x*=p
            u*=p
        return u
    counts=Counter()
    for p,scale,first,exponent in product((2,3,5),(1,2),(4,17,F(1,6)),(-2,1,3)):
        second=16-first
        insertion=F(p)**exponent
        # Undo an insertion by the first coordinate of (insertion, 2*insertion).
        # A positive exponent tests a norm-increasing inverse map.
        assert max(norm(insertion,p),norm(2*insertion,p))==norm(insertion,p)
        inverse=1/insertion
        assert norm(inverse,p)*norm(insertion,p)==1
        branch=max(4*norm(first,p)**scale,4*norm(second,p)**scale,2*norm(9,p)**scale)
        for a in range(1,6):
            total=Counter()
            for j in range(a+1):
                for h in range(j+1):
                    payment=a+j
                    # Use every term even if it contains a denominator at p.
                    entry=first**h*second**(j-h)*9**(a-j)*comb(j,h)
                    restored=entry*insertion**a
                    assert restored*inverse**a==entry
                    assert norm(entry,p)**scale*2**payment<=branch**a
                    assert comb(a,j)<=2**payment
                    for marked in combinations(range(a),j):
                        total[marked]+=entry
                    counts['terms']+=1
                    counts['nonintegral at prime']+=norm(entry,p)>1
            assert len(total)==2**a
            assert all(x==16**len(key)*9**(a-len(key)) for key,x in total.items())
            assert (a+1)*(a+2)//2<=(a+1)**2
            counts['trees']+=1
    print('Two branch counts and prime norms',dict(counts))


def check_factor_lengths():
    # The output exponent h has no divisibility condition. Crossing
    # an exact integer threshold raises 1 + floor(xi / unit) by one.
    totals=Counter()
    for a,b,r,q,h in product((2,3),(1,2,3,4),(1,2,5),(F(5),F(17,3)),(1,3)):
        N=b*(b+1)
        M=2*a*N
        delta=F(1,5)
        k=40
        ell=k*h
        assert ell>=k and 0<2*delta<q<ell*delta
        unit=M*r*q
        threshold=ell*unit
        def length(xi):
            return 1+xi//unit
        values=(F(0),unit/3,threshold-F(1,13),threshold,
                threshold+F(1,17),threshold+2*unit,3*threshold)
        assert [length(x) for x in values[2:5]]==[ell,ell+1,ell+1]
        totals['not divisible by r']+=int(h%r!=0)
        for xi in values:
            assert length(xi)>=1
            for alpha in (F(0),F(1,11),F(3)):
                assert alpha*xi/M<=length(xi)*alpha*r*q
                totals['prices']+=1
        for j in (1,2,3):
            for charges in product(values,repeat=j):
                needed=sum(map(length,charges))
                if needed<=j*ell:
                    totals['retained']+=1
                    totals['retained with long factor']+=any(length(t)>ell for t in charges)
                else:
                    assert j*ell*unit < unit*needed <= sum(charges)+j*unit
                    assert sum(charges)>j*ell*M*r*(q-delta)
                    totals['discarded']+=1
                    for nominal in (F(-7,3),F(1,3),F(41,2)):
                        assert j*ell*M*r*nominal-sum(charges)<j*ell*M*r*(nominal-q+delta)
    assert all(totals[key] for key in ('retained','discarded','retained with long factor'))
    print('Integer supply lengths',dict(totals))


def check_rounding():
    # One common coupling works for the identity map and for rounding.
    # Move copies from offset 0 to 1,...,b-1, then from the right face
    # back to t. In a product, each leg can permute its list independently.
    counts=Counter()
    def offsets(t,b):
        before,after=[],[]
        for u,j in product(range(t),range(b)):
            a=u+b*(j==b-1)
            z=j+1 if a==0 else min(a,t)
            before.append(a)
            after.append(z)
            assert abs(z-a)<b
        assert sorted(after)==[i+1 for i in range(t) for _ in range(b)]
        assert sum(a!=z for a,z in zip(before,after))==2*(b-1)
        assert sum(abs(a-z) for a,z in zip(before,after))==b*(b-1)
        if (t,b)==(6,3):
            assert [before.count(i) for i in range(9)]==[2,2,2,3,3,3,1,1,1]
            assert [after.count(i) for i in range(9)]==[0,3,3,3,3,3,3,0,0]
        return before,after
    for t in range(1,16):
        for b in range(1,t+1):
            offsets(t,b)
            counts['all widths']+=1
    for H in (2,3,4,5,6):
        s=H**2
        for b in range(1,8):
            N=s*b
            B=H*b
            assert N+B+b<=2*N
            old,new=offsets(B,b)
            assert F(sum(x!=y for x,y in zip(old,new)),B*b)<=F(2,B)
            counts['coupled lists']+=1
            for x in range(2*N+1):
                assert (x+H*b-1)//b<=2*s+H-1<3*s
                for z,r in zip(old,new):
                    assert abs((x+z)//b-(x+r)//b)<=1
                    assert (x+z+b)//b==(x+z)//b+1
                assert sum((x+i+1)//b-(x+i)//b for i in range(H*b))==H
                counts['axis lists']+=1
                counts['boundary lists']+=x==2*N
    H,b=2,3
    for a in (2,3):
        weights=tuple(range(1,a+1))
        t=H*b
        for x in product(range(b),repeat=a):
            cols=list(product(*([range(t)]*a+[range(b)])))
            jumps=misses=0
            for i,weight in enumerate(weights):
                original=Counter()
                permuted=Counter()
                for col in cols:
                    z,j=col[:-1],col[-1]
                    ordinary=tuple(u+v+(l==i) for l,(u,v) in enumerate(zip(x,z)))
                    shifted=tuple(u+v+b*(l==i and j==b-1)
                                  for l,(u,v) in enumerate(zip(x,z)))
                    step=shifted[i]-x[i]
                    corrected=list(shifted)
                    corrected[i]=x[i]+(j+1 if step==0 else min(step,t))
                    original[ordinary]+=1
                    permuted[tuple(corrected)]+=1
                    if i==0:jumps+=j==b-1
                    misses+=weight*(tuple(corrected)!=shifted)
                    assert abs(corrected[i]-shifted[i])<b
                assert permuted==original
            assert b*jumps==len(cols)
            assert misses*t<=2*sum(weights)*len(cols)
            counts['common layouts']+=1
    print('Averaging a step of length b',dict(counts))


def check_boundary():
    # Recover chains from their actual unit edges. Keep empty chains and
    # compare the complete multiplicities after rounding both boxes.
    tested=0
    for a,H,b in product((2,3),(2,3),(1,2,3)):
        s=H**2
        # Also use unit blocks of lengths q^2 in the preliminary join.
        for t in (1,s):
            n=t*b
            coords=range(n)
            starts={}
            for x in product(coords,repeat=a):
                left=(x[0],x[1]+1)+x[2:]
                right=(x[0]+1,x[1])+x[2:]
                starts[left]=right
            seen=set()
            pairs=[]
            for first in set(starts)-set(starts.values()):
                last=first
                while last in starts:
                    assert last not in seen
                    seen.add(last)
                    last=starts[last]
                pairs.append((first,last))
            assert len(seen)==n**a
            for rest in product(coords,repeat=a-2):
                point=(0,0)+rest
                pairs.append((point,point))
            assert len(pairs)==2*n**(a-1)
            assert sum(right[0]-left[0] for left,right in pairs)==n**a
            observed=Counter(tuple(u//b for u in left+right) for left,right in pairs)
            expected={}
            for col in product(range(t),repeat=a-1):
                u,rest=col[0],col[1:]
                expected[(0,u)+rest+(u,0)+rest]=b**(a-1)
                expected[(u,t)+rest+(t,u)+rest]=b**(a-1)
            assert observed==expected
            tested+=len(pairs)
    print('Chain pairs with both indices retained',tested)


def check_image():
    # Two cells. Each has an ordinary matrix and a wire. In the full
    # product the internal wire contraction gives one end wire. On
    # individual terms this identity can fail, even at unequal ends.
    bits=(0,1)
    coords=list(product(bits,repeat=6))
    totals=Counter()
    for T in ((16,0,0,9),(3,-2,4,1)):
        U={(x,y,i,j):T[2*x+y]*(i==j) for x,y,i,j in product(bits,repeat=4)}
        def join(left,right):
            return {(x,y,z,t,i,l):sum(left[x,y,i,j]*right[z,t,j,l] for j in bits)
                    for x,y,z,t,i,l in coords}
        whole=join(U,U)
        assert all(whole[x,y,z,t,i,l]==T[2*x+y]*T[2*z+t]*(i==l)
                   for x,y,z,t,i,l in coords)
        assert sum(map(abs,whole.values()))==2*sum(map(abs,T))**2
        for prime in (2,3,5):
            # V is integral away from prime. Its bit indices are not
            # a separate wire. Carry both rational summands to the join.
            V={v:F(1+sum((i+1)*a for i,a in enumerate(v)),prime) for v in U}
            parts=(V,{v:U[v]-V[v] for v in V})
            terms=[]
            for L,R in product(parts,repeat=2):
                Z=join(L,R)
                bound=max(prime_norm(a,prime) for a in L.values())*max(
                      prime_norm(a,prime) for a in R.values())
                assert max(prime_norm(a,prime) for a in Z.values())<=bound
                terms.append(Z)
                totals['nonzero unequal ends']+=sum(
                    i!=l and Z[x,y,z,t,i,l]!=0 for x,y,z,t,i,l in coords)
            assert all(sum(Z[v] for Z in terms)==whole[v] for v in coords)
            # Disjoint pairs of indices are used at the internal vertex
            # even if its reference position is shared with another vertex.
            # Matrices can now read both the ordinary and the end indices.
            for code in range(4):
                def image(A):
                    ans=Counter()
                    for x,y,z,t,i,l in coords:
                        for v,w in product(bits,repeat=2):
                            keep=((x+i+v+code)%3 and (y+2*z+code)%5
                                  and (t+l+w+code)%3)
                            if keep:
                                # Both indices survive a common final site.
                                ans[2*v+w]+=A[x,y,z,t,i,l]
                    return [ans[i] for i in range(4)]
                out=image(whole)
                assert max(map(abs,out))<=sum(map(abs,whole.values()))
                values=[image(term) for term in terms]
                assert all(sum(row[i] for row in values)==out[i] for i in range(4))
                for term,row in zip(terms,values):
                    assert max(prime_norm(x,prime) for x in row)<=max(
                        prime_norm(x,prime) for x in term.values())
                totals['off-diagonal outputs']+=sum(out[i]!=0 for i in (1,2))
                totals['nonzero forms']+=int(sum(x*(i+1) for i,x in enumerate(out))!=0)
                totals['joined entries']+=len(coords)
    assert min(totals.values())>0
    print('Additional check of joins and local maps',dict(totals))


def check_batches():
    # One letter A is d copies of T=diag(16,9). For every positive
    # number of A's, sort each of the d root choices by branch counts.
    # Combine the sorted lists over occupied cells, including singletons.
    from math import prod
    tested=Counter()
    for d,cells in product((1,2,3,4), ((1,), (0,1,2), (2,0,3), (3,))):
        n=d*sum(cells)
        powers=Counter({0:1})
        for k in cells:
            if not k:
                continue
            for _ in range(d):
                nxt=Counter()
                for i,a in powers.items():
                    for j in range(k+1):
                        nxt[i+j]+=a*comb(k,j)
                        tested['branch groups']+=1
                powers=nxt
        assert [powers[t] for t in range(n+1)]==[comb(n,t) for t in range(n+1)]
        assert sum(powers[t]*16**t*9**(n-t) for t in powers)==25**n
        assert len(powers)<=prod((k+1)**d for k in cells)
        for v in (2,3,5):
            for t in powers:
                assert prime_norm(16**t*9**(n-t),v)==prime_norm(16,v)**t*prime_norm(9,v)**(n-t)
                tested['power norms']+=1
    print('Positive batch powers at all occupied cells',dict(tested))


def check_letter_charges():
    # 2^d for A can have negative G at 2. Keep all counts of a word,
    # including its actual wires from the fine grid to the distant ends.
    tested=Counter()
    for m,lam,d,F0,E in product((1,2,4),(F(1,3),F(3,2)),(1,3),(1,7),(1,3)):
        a,w0=3,4
        delta=F(1,11)
        eps=delta
        eta=(41*a*E+F0)*delta
        D=F(100*E)
        q=D-delta/2
        gamma=q-2*delta
        assert 0<(40*a*E+F0)*delta<eta
        assert 0<gamma<q<D and D>3*delta
        for c,log_mass in product((F(0),F(2,3)),(0,3)):
            b=max(1,ceil(lam*log_mass/delta),ceil(w0*a*(2+lam)/delta))
            t=b*b
            N=t+b
            M=2*a*N
            assert N+t+b==2*N and lam<=M*delta
            assert c+2*delta+F((b-1)*w0,t)*(a*(2+lam))<=c+3*delta
            assert F(2*M,N)*(D-gamma+5*E*delta)<32*a*E*delta
            assert 32*a*E*delta+8*E*delta<eta
            u=F(1,4)
            goal=[u-d*lam]+[u]*(m-1)
            # Endpoint at 50. Entries 0 (M-N), 1 (N), so Q is exact.
            Q=50*M-N
            letters=[
                (d,u+F0*delta,[g+F0*eps for g in goal]),
                (log_mass,b*(c+2*delta),[b*(c+eps)]*m),
                (1,2+lam,[2]*m),
                (1,Q+lam,[Q]*m)]
            for height,fee,G in letters:
                assert lam*height+sum(G)<=m*fee
                tested['negative G entries']+=int(min(G)<0)
            for alpha in (F(0),F(1,13),F(5)):
                assert alpha*b*(c+eps)/M==alpha*letters[1][2][0]/M
                assert alpha*2/M==alpha*letters[2][2][0]/M
                assert alpha*(50*(M-N)+49*N)/M==alpha*letters[3][2][0]/M
            h,r=3,2
            budget=h*r*M*gamma
            def many(j):
                return ceil(budget/letters[j][1])-1
            for counts in ((1,0,0,0),(1,2,3,4),(9,8,7,6),(many(0),0,0,0),(0,0,0,many(3))):
                height,fee=[sum(count*t0[i] for count,t0 in zip(counts,letters)) for i in (0,1)]
                G=[sum(count*t0[2][v] for count,t0 in zip(counts,letters)) for v in range(m)]
                assert lam*height+sum(G)<=m*fee<m*h*r*M*(q-2*delta)
                assert lam*height+sum(G)-m*h*r*M*(q-delta)+h*r*M*delta<(1-m)*h*r*M*delta
                tested['words']+=1
                tested['wire-only words']+=counts[3]>0 and not any(counts[:3])
    assert all(tested.values())
    print('Per-letter error, motion and product budgets',dict(tested))


def check_distant_lists():
    # All roots are bounded by integer squares. Avoid real arithmetic.
    from math import isqrt
    def square(x,y):
        return sum((u-v)**2 for u,v in zip(x,y))
    def upper(x,y):
        q2=(4096**2)*square(x,y)
        v=isqrt(q2)
        return F(v+int(v*v<q2),4096)
    def shift(x,y,n):
        return tuple(u+n*(u-v) for u,v in zip(x,y))
    assert 2*(2*4+6*5)==76==8*10-2*2
    total=Counter()
    data=(((-1,0),(1,0)),((0,0),(3,0),(0,4)),((1,2),(4,2),(1,6)))
    for pos,b in product(data,(1,2)):
        a=len(pos)
        source=pos+((0,0),)
        t=b*b
        N=b+t
        M=2*a*N
        delta=F(1,16)
        def counts(y):
            assert all(0<=r<=2*N for r in y)
            return y+(M-sum(y),)
        def bump(y,i,k):
            return tuple(u+k*(j==i) for j,u in enumerate(y))
        for x in product(range(N+t),repeat=a):
            for l in (1,b):
                common=list(counts(x))
                common[-1]-=l
                assert min(common)>=0
                for i in range(a):
                    leg=common[:]
                    leg[i]+=l
                    assert tuple(leg)==counts(bump(x,i,l))
                total['joint changes']+=1
        for i,j in combinations(range(a),2):
            d=upper(pos[i],pos[j])
            assert d**2==square(pos[i],pos[j])
            lo=shift(pos[j],pos[i],1000)
            hi=shift(pos[i],pos[j],1000)
            De=upper(lo,hi)
            assert De**2==square(lo,hi)
            assert upper(lo,pos[j])+upper(hi,pos[i])==De-d
            left=[upper(lo,x) for x in source]
            right=[upper(hi,x) for x in source]
            for x,A,B in zip(source,left,right):
                assert (A-delta)**2<=square(lo,x)<=A**2
                assert (B-delta)**2<=square(hi,x)<=B**2
                assert A+B<=De+delta
            def Q(y,prices):
                return sum(k*r for k,r in zip(counts(y),prices))
            edges=chains=0
            for other in product(range(N),repeat=a-2):
                for u in range(N):
                    for (p,q),k in (((0,u),u),((u,N),N-u)):
                        start=list(other)
                        start.insert(i,p)
                        start.insert(j,q)
                        finish=bump(bump(start,i,k),j,-k)
                        edges+=k
                        chains+=1
                        for z in product(range(t),repeat=a):
                            x=tuple(v+w for v,w in zip(start,z))
                            y=tuple(v+w for v,w in zip(finish,z))
                            assert Q(x,left)+Q(y,right)<=M*De-k*d+3*M*delta
                            total['shifted ends']+=1
                            total['empty chains']+=int(k==0)
            assert edges==N**a and chains==2*N**(a-1)
            total['directions']+=1
    assert all(total.values())
    print('Distant pairs, exact grid steps and shared offsets',dict(total))



if __name__=='__main__':
    check_rounding()
    check_boundary()
    check_image()
    check_batches()
    check_letter_charges()
    check_distant_lists()
    check_overlap()
    check_tree_payments()
    check_factor_lengths()
    print('multi-indices and no permissible decrease',*local())
    check_grade_table()
    check_upper_bounds()
    check_exclusion_margin()
    check_joint_budget()
    check_log_sign()
    check_single_target()
    check_cube()
    check_coefficients()
