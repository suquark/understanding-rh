"""Test the sort and the cyclic shift along edges with one changed bit."""
from functools import lru_cache
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")


def near(x,y):
    d=x^y
    return not d or not (d & (d-1))


def neighbours(p,d):
    return tuple(p^(1<<j) for j in range(d))


def cube(d):
    n=1<<d
    links=[neighbours(p,d) for p in range(n)]
    for p,row in enumerate(links):
        assert len(set(row))==d and p not in row
        for j,q in enumerate(row):
            assert links[q][j]==p and (p^q)==1<<j
        # Reach zero by clearing bits.
        a=p
        for j in range(d):
            if a>>j&1:a=links[a][j]
        assert a==0
    assert sum(map(len,links))==n*d
    return n,n*d//2


@lru_cache(None)
def network(b):
    """Ordinary ascending sort, using the same binary order at every merge."""
    stages=[[] for _ in range(b*(b+1)//2)]
    def merge(start,m,reverse,t):
        if not m:
            return
        n=1<<(m-1)
        for i in range(start,start+n):
            stages[t].append((i+n,i) if reverse else (i,i+n))
        merge(start,m-1,reverse,t+1)
        merge(start+n,m-1,reverse,t+1)
    def sort(start,m,reverse,t):
        if not m:
            return
        sort(start,m-1,False,t)
        sort(start+(1<<(m-1)),m-1,True,t)
        merge(start,m,reverse,t+m*(m-1)//2)
    sort(0,b,False,0)
    for layer in stages:
        assert sorted(i for pair in layer for i in pair)==list(range(1<<b))
        assert all(near(i,j) for i,j in layer)
    return stages


def history(data):
    b=len(data).bit_length()-1
    assert len(data)==1<<b
    H=[list(data)]
    for stage in network(b):
        u=H[-1].copy()
        for i,j in stage:
            if u[i]>u[j]:
                u[i],u[j]=u[j],u[i]
        H.append(u)
    return H


def verify(H,low):
    """Check one visible location per comparison, independently of its value."""
    b=len(H[0]).bit_length()-1
    assert 0<=low<=b
    if len(H)!=1+b*(b+1)//2:
        return False
    for k,stage in enumerate(network(b)):
        for i,j in stage:
            x,y=i>>low,j>>low
            assert near(x,y)
            if b-low>=2 and x!=y:
                assert y in neighbours(x,b-low)
                assert (x^y).bit_length()-1==neighbours(x,b-low).index(y)
            if [H[k+1][i],H[k+1][j]]!=sorted([H[k][i],H[k][j]]):
                return False
    return True


def check_histories():
    total=0
    for b in range(5):
        for data in product((0,1),repeat=1<<b):
            H=history(data)
            assert H[-1]==sorted(data)
            total+=1
    errors=0
    for b in range(11):
        # Original positions distinguish ties. Each history is deterministic.
        data=[((i*(i+3)+2*i+1)%7,i) for i in range(1<<b)]
        H=history(data)
        assert H[-1]==sorted(data)
        for low in range(b+1):
            assert verify(H,low)
            if b<=4:
                for layer in H[1:]:
                    for i,old in enumerate(layer):
                        layer[i]=(-1,-1)
                        assert not verify(H,low)
                        layer[i]=old
                        errors+=1
    assert history([3,1,2,4])[-1]==[1,2,3,4]
    assert not near(1,2)  # Adjacent addresses 01 and 10 have no cable.
    print("Exhaustive binary sorts up to 16 slots:",total,"rejected mutations:",errors)


def route(source,d):
    p=source
    seq=[p]
    for j in reversed(range(d)):
        mask=(1<<j)-1
        if p&mask==mask:
            p^=1<<j
        assert near(seq[-1],p)
        seq.append(p)
    return seq


if __name__=='__main__':
    src=(Path(__file__).parent/'gap-diagonal.tex').read_text()
    assert 'from high to low' in src
    assert r'lower \(j\) bits are all one' in src and r'\(\ell\) layers suffice' in src
    assert route(3,3)==[3,7,5,4]
    data=[cube(b) for b in range(2,15)]
    for b in range(1,15):
        n=1<<b
        steps=list(zip(*(route(p,b) for p in range(n))))
        assert all(sorted(v)==list(range(n)) for v in steps)
        assert steps[-1]==tuple(range(1,n))+(0,)
        for v,w in zip(steps,steps[1:]):
            perm=dict(zip(v,w))
            assert all(perm[perm[p]]==p for p in range(n))
    print('Hypercube addresses and bit flips',*[sum(v) for v in zip(*data)])
    check_histories()
