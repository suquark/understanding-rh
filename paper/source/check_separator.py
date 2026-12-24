"""Count all parallel edges and replay each part at the two separation scales."""
from collections import Counter
from itertools import combinations, product
from random import Random

if not __debug__:
    raise SystemExit('Run with assertions enabled.')
R = 32
stats = Counter()


def next_port(p):
    return p//4*4+(p+1)%4


def graph(n,edges):
    mate = list(range(4*n))
    free = [4*i for i in range(n)]
    for a,b in edges:
        p = free[a]
        free[a] += 1
        q = free[b]
        free[b] += 1
        assert p//4==a and q//4==b
        mate[p],mate[q] = q,p
    return mate


def walks(mate,name,tree):
    result = {}
    for root in set(name):
        assert name[root]==root
        p = 4*root
        order = []
        while True:
            assert name[p//4]==root and len(order)<len(mate)
            order.append(p)
            p = next_port(mate[p] if p in tree else p)
            if p==4*root:
                break
        result[root] = order
    assert sorted(p for seq in result.values() for p in seq)==list(range(len(mate)))
    return result


def euler(mate,orders,names,alive):
    # Contract the trees and delete loops and all parts outside alive.
    to = lambda p: names[mate[p]//4]
    rows = {i:[p for p in orders[i] if to(p)!=i and to(p) in alive] for i in alive}
    successor = {p:q for ports in rows.values() for p,q in zip(ports,ports[1:]+ports[:1])}
    vertices = {i for i in alive if rows[i]}
    v = len(vertices)
    c = 0
    while vertices:
        c += 1
        todo = [vertices.pop()]
        while todo:
            for p in rows[todo.pop()]:
                if to(p) in vertices:
                    vertices.remove(to(p))
                    todo.append(to(p))
    seen = set()
    faces = []
    for p in successor:
        if p in seen:
            continue
        q,k = p,0
        while q not in seen:
            seen.add(q)
            q = successor[mate[q]]
            k += 1
        assert q==p and k>=2
        faces.append(k)
    g,r = divmod(2*c-v+len(seen)//2-len(faces),2)
    assert r==0 and g>=0
    changes = sum(to(p)!=to(q) for p,q in successor.items())
    assert changes<=sum(k for k in faces if k>=3)<=6*v+12*g
    return g


def counts(mate,names):
    return sum(names[p//4]!=names[q//4] for p,q in enumerate(mate))


def step(mate,Q,old,tree,g,limit=R):
    paths = walks(mate,old,tree)
    to = lambda p: old[mate[p]//4]
    load = {i:len(seq)//4+Q*sum(to(p)!=i for p in seq) for i,seq in paths.items()}
    winners,picks = {},set()
    prior = lambda j:(-load[j],j)
    for i in sorted(paths,key=prior):
        counter=Counter(to(p) for p in paths[i] if winners.get(to(p))==to(p))
        # Eligible earlier centres are processed by name, not by load.
        candidates=sorted(counter)[:limit]
        j=next((j for j in candidates if R*Q*counter[j]>load[i]),i)
        if i==j:
            assert R*Q*sum(counter.values()) <= len(counter)*load[i]
            if len(counter)>R:
                stats['centres with more than R earlier neighbours']+=1
        winners[i]=j
        if i!=j:picks.add(min(p for p in paths[i] if to(p)==j))
    nxt=[winners[i] for i in old]
    newtree=tree|picks|{mate[p] for p in picks}
    data=([load[i] for i in old],nxt,picks,newtree)
    assert len(newtree)==2*(len(nxt)-len(set(nxt)))
    levels=sorted(set(load.values()))
    n=len(old)
    x,y=Q*counts(mate,old),Q*counts(mate,nxt)
    adjacent=Counter((i,to(p)) for i,seq in paths.items() for p in seq
                     if winners[i]==i and i<to(p)==winners[to(p)])
    C=2*Q*sum(adjacent.values())
    price=sum(min(load[i],load[j]) for i,j in adjacent)
    prior=charge=0
    for upper in levels:
        alive={i for i in paths if load[i]>=upper}
        assert euler(mate,paths,old,alive)<=g
        pairs={(i,to(p)) for i in alive for p in paths[i] if i<to(p) and to(p) in alive}
        assert len(pairs)<=3*len(alive)+6*g
        charge+=(upper-prior)*(3*len(alive)+6*g)
        prior=upper
        stats['load levels']+=1
    assert R*C<=2*price<=2*charge
    assert charge==3*(n+x)+6*g*max(load.values())
    assert x-C<=R*(x-y)
    D=n+2*g*max(load.values())
    assert 2*R*(y-D)<=(2*R-1)*(x-D)
    assert 128*y<=127*x+D
    after=Counter(nxt)
    for p,q in enumerate(mate):
        if nxt[p//4]!=nxt[q//4]:
            after[nxt[p//4]]+=Q
    assert max(after.values())<=(R+1)*max(load.values())
    stats['mergers']+=1
    return data


def replay(mate,Q,keys,history):
    """Rerun each part from singleton vertices, reading only exterior history at a cut."""
    parts={}
    for v,k in enumerate(keys):parts.setdefault(k,[]).append(v)
    for key,rows in parts.items():
        assert key in rows
        current={v:v for v in rows}
        for pairs in history:
            load=Counter(current.values())
            edges={i:Counter() for i in load}
            outside={}
            for v in rows:
                i=current[v]
                for p in range(4*v,4*v+4):
                    u=mate[p]//4
                    if keys[u]==key:j=current[u]
                    else:
                        j,c,nextj=pairs[u]
                        assert j not in current.values()
                        assert outside.setdefault(j,(c,nextj))==(c,nextj)
                    if i==j:continue
                    load[i]+=Q
                    edges[i][j]+=1
            nexts={}
            for i in sorted(load,key=lambda j:(-load[j],j)):
                eligible=[]
                for j,n in edges[i].items():
                    if j in outside:c,j2=outside[j]
                    elif j in nexts:c,j2=load[j],nexts[j]
                    else:continue
                    if (-c,j)<(-load[i],i) and j==j2:
                        eligible.append(j)
                # Replay from the information visible inside this part.
                nexts[i]=i
                for j in sorted(eligible)[:R]:
                    if R*Q*edges[i][j]>load[i]:
                        nexts[i]=j
                        break
                assert nexts[i] in load
            for v,i in current.items():
                assert pairs[v]==(i,load[i],nexts[i])
            current={v:nexts[i] for v,i in current.items()}
        assert set(current.values())=={key}
        stats['whole parts replayed']+=1


def run(mate,Q,rounds):
    old,tree=list(range(len(mate)//4)),set()
    g=euler(mate,walks(mate,old,tree),old,set(old))
    history=[]
    for _ in range(rounds):
        out=step(mate,Q,old,tree,g)
        history.append(list(zip(old,out[0],out[1])))
        yield old,tree,out
        old,tree=out[1],out[3]
    replay(mate,Q,old,history)


def path():
    mate=graph(7,[(i,i+1) for i in range(6)])
    steps=list(run(mate,2,3))
    history=[list(zip(old,data[0],data[1])) for old,_,data in steps]
    for r,((old,tree,data),want) in enumerate(zip(steps,[
            ([3,5,5,5,5,5,3],[1,1,1,3,3,5,5],12),
            ([5,6,4],[3]*7,4),([7],[3]*7,0)])):
        load,nxt,picks,newtree=data
        assert ([load[i] for i in sorted(set(old))],nxt,counts(mate,old))==want
        replay(mate,2,nxt,history[:r+1])
        for row in range(r+1):
            for k in range(7):
                for j in range(3):
                    bad=[t.copy() for t in history[:r+1]]
                    z=list(bad[row][k])
                    z[j]+=1
                    bad[row][k]=tuple(z)
                    try:
                        replay(mate,2,nxt,bad)
                    except AssertionError:
                        stats['corrupted histories rejected']+=1
                    else:
                        raise AssertionError('incorrect history accepted')
    edges=[(0,1),(1,3),(3,2),(2,4),(4,5),(5,6)]
    for reverse in (False,True):
        if reverse:edges[1],edges[2]=edges[2],edges[1]
        assert next(run(graph(7,edges),2,1))[2][1][3]==1
    for Q in (2,96):
        last=list(run(mate,Q,4*R*(4*Q).bit_length()))[-1]
        assert len(set(last[2][1]))==1


def bundles(sequence,center_size,limit=R):
    # A long path supplies one outward edge at a time, using only three ports.
    first=[0]+[center_size+256*i for i in range(max(sequence))]
    mate=list(range(4*(first[-1]+256)))
    old,tree=[],set()
    def link(p,q):
        assert p!=q and mate[p]==p and mate[q]==q
        mate[p],mate[q]=q,p
    for v,end in zip(first,first[1:]+[len(mate)//4]):
        old.extend([v]*(end-v))
        for s in range(v,end-1):
            p,q=4*s+2,4*(s+1)
            link(p,q)
            tree.update((p,q))
    seen=Counter()
    for v,j in enumerate(sequence):
        link(4*v+1,4*(first[j]+seen[j])+1)
        seen[j]+=1
    assert all(mate[p]==p for p in range(3,len(mate),4))
    g=euler(mate,walks(mate,old,tree),old,set(old))
    load,nxt,_,_=step(mate,2,old,tree,g,limit)
    return first.index(nxt[0]),load[0]


def small_graphs():
    for nums in product(range(3),repeat=6):
        edges=[e for e,n in zip(combinations(range(4),2),nums) for _ in range(n)]
        if max(Counter(u for e in edges for u in e).values(),default=0)>4:
            continue
        for Q in (2,96):
            for _ in run(graph(4,edges),Q,3):
                pass
        stats['small multigraphs']+=1
    rng=Random(7153)
    for n in range(1,35):
        for _ in range(4):
            p=list(range(4*n))
            rng.shuffle(p)
            mate=list(range(4*n))
            for j in range(rng.randrange(2*n+1)):
                a,b=p[2*j:2*j+2]
                mate[a],mate[b]=b,a
            for _ in run(mate,2*rng.randrange(1,97),5):
                pass
            stats['arbitrary rotations']+=1


if __name__=='__main__':
    path()
    # The 33rd earlier neighbour has nine edges. Its test would
    # pass by itself, yet the bounded scan must leave the centre alone.
    sequence=list(range(1,33))+[33]*9
    assert bundles(sequence,46)==(0,128)
    assert bundles(sequence,46,limit=None)==(33,128)
    assert bundles(list(range(1,32))+[32]*9+[33],46)==(32,128)
    assert stats['centres with more than R earlier neighbours']>0
    # Both qualify. The smaller name comes first even if its load is smaller.
    assert bundles([1,2,2],10)==(1,16)
    assert bundles([1,2,1],121)==(1,127)
    assert bundles([1,1,2],121)==(1,127)
    assert bundles([1,2,1],122)==(0,128)
    small_graphs()
    print(dict(stats))
