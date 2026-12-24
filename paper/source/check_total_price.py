"""Integer targets, complete batches and calibration by joined wires.

The last check tests the numerical implications of the cap and deficit
inequalities. Its trial values need not be global price rows.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod, comb

if not __debug__:
    raise SystemExit("Enable assertions.")

def tensor(*xs):
    return tuple(prod(t) for t in product(*xs))

def size(x):
    return sum(map(abs,x))

def norm(xs,p):
    assert any(xs)
    d=1
    while all(x%(p*d)==0 for x in xs):
        d*=p
    return F(1,d)

def ceil_log(n):
    k=(n-1).bit_length()
    assert 2**k>=n>F(2)**(k-1)
    return k

def target_examples():
    count=Counter()
    for A,primes in [((16,9),(2,3)),((6,-6),(2,3)),((0,30,-60),(2,3,5))]:
        for w in range(4):
            C=tensor(*([(1,1)]*w))
            U=tensor(A,C)
            assert size(U)==size(A)*2**w
            # An attached wire changes the mass and has unit prime norm.
            for mask in product((0,1),repeat=len(A)):
                image=sum(i*j for i,j in zip(A,mask))
                assert max(map(abs,tensor((image,),C)))==abs(image)<=size(A)
                count['ordinary entries']+=1
            for d in range(1,5):
                new=tensor(*([A]*d), C)
                assert size(new)==2**w*size(A)**d
                for p in primes:
                    assert norm(U,p)==norm(A,p)
                    assert norm(new,p)==norm(A,p)**d
                    count['clearing and scaling']+=1
    # A concrete grouped expansion. Every coordinate on each Hamming
    # layer factors as the same power of 16 times the same power of 9.
    for k in range(1,10):
        values=tensor(*([(16,9)]*k))
        for p in (2,3):
            z=[0]*len(values)
            for i in range(k+1):
                layer=[16**i*9**(k-i) if j.bit_count()==i else 0 for j in range(2**k)]
                assert layer.count(16**i*9**(k-i))==comb(k,i)
                assert norm(layer,p)==(F(1,16**i) if p==2 else F(1,9**(k-i)))
                z=[a+b for a,b in zip(z,layer)]
                count['grouped terms']+=1
            assert z==list(reversed(values))
    print('Integer targets',dict(count))

def price_bounds():
    count=Counter()
    for A,m,wires in [((1,),1,()), ((16,9),2,(F(5,4),)),
                      ((0,30,-60),3,(F(1,9),F(1),F(4,3)))]:
        for h,lam in product((F(1,2),F(1,16)),(F(1), F(1,4))):
            # K copies of the target and q copies of each long wire per position.
            M=len(wires)
            L=ceil_log(size(A))
            u=max(1,-(-lam//h))
            q=u*(size(A).bit_length()+8*M)+1
            K=q*q
            total=K**M
            end=lam*q*M*total/(K*total)
            assert end==lam*M/q<=h/8
            assert (lam*L+end)/q<h
            # Compare x to lambda log2 ||A||_1 by integer powers.
            def fits(x):
                y=x/lam
                return F(2)**y.numerator<=size(A)**y.denominator
            for cap in (F(0),h,3*h,7*h):
                for pi in (cap-3*h,cap-h,cap,cap+2*h):
                    score=m*(cap-pi-3*h)
                    for d in (1,2,17):
                        # The exact trigger is independent of the batch size.
                        y=d*score/lam
                        assert (F(2)**y.numerator<=(size(A)**d)**y.denominator)==fits(score)
                        count['batch comparisons']+=1
                    if fits(score):
                        assert fits(m*(cap-pi)-3*m*h)
                        count['zero caps']+=cap==0
            for goal in (F(0),h,lam*L,lam*L+2*h):
                for loss in (F(0),h/2,h,2*h):
                    # One low local wire can only increase the aggregate
                    # deficit. At a selected translate all deficits are
                    # nonnegative even when some local readings are negative.
                    missing=loss if wires else F(0)
                    selected=fits(goal+q*missing-end)
                    if missing>=h:
                        assert not selected
                        count['excluded low wires']+=1
                    if selected:
                        assert fits(goal-h) and missing<h
                        count['selected cells']+=1
    assert len(count)==4 and min(count.values())>0
    print('Conditional implications',dict(count))


if __name__=='__main__':
    target_examples()
    price_bounds()

def translated_lines():
    from collections import Counter
    tests=0
    for q,steps in product((1,2,3), ((),((2,1),),((2,1),(-1,2)),((0,0),(1,1),(1,1)))):
        s=len(steps)
        K=q*q
        B=list(product(range(K),repeat=s))
        translate=lambda w: tuple(sum(j*z[k] for j,z in zip(w,steps)) for k in range(2))
        scale=lambda z,r: tuple(r*b for b in z)
        add=lambda x,y: tuple(a+b for a,b in zip(x,y))
        target=lambda w: F(5+sum(translate(w))%6,7)
        wire=lambda i,w: F((i+sum(translate(w)))%5,8)
        caps={w:target(w)+q*sum(wire(i,w) for i in range(s)) for w in B}
        total=K*sum(target(w) for w in B)
        for i,z in enumerate(steps):
            signatures=Counter()
            for w in B:
                start=w[:i]+(0,)+w[i+1:]
                signatures[start]+=1
                chain=[w[:i]+(r,)+w[i+1:] for r in range(K)]
                x=translate(start)
                assert [translate(v) for v in chain]==[add(x,scale(z,r)) for r in range(K)]
                assert add(translate(chain[-1]),z)==add(x,scale(z,K))
                total+=q*sum(wire(i,v) for v in chain)
            assert set(signatures.values())=={K}
        assert total==K*sum(caps.values())
        pick=min(B,key=caps.get)
        mean=total/(K*len(B))
        assert target(pick)<=mean and all(q*wire(i,pick)<=mean for i in range(s))
        tests+=len(B)
    print('Joint translates (including zero and repeated displacements)',tests)


if __name__=='__main__':
    translated_lines()
