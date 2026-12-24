"""Check the terminal order, face counts and changes of genus for marked paths."""
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit('Run Python without -O.')

text = ''.join(Path(__file__).with_name('gap-separator.tex').read_text().split())
assert 'A_0,' in text and 'B_0,' in text
assert '1,2,3' in text and '1,2,1' in text

def connect(p,a,b):
    assert a!=b and p[a]==a and p[b]==b
    p[a],p[b]=b,a

def follow(p,a):
    b=p[a]
    return 4*(b//4)+(b+1)%4

def circuit(p,a):
    u=a
    while True:
        yield u
        u=follow(p,u)
        if u==a:
            return

def faces(p):
    seen=set()
    f=0
    for a in range(len(p)):
        if a not in seen:
            seen.update(circuit(p,a))
            f+=1
    return f

def component_count(p):
    s=set(range(len(p)//4))
    c=0
    while s:
        c+=1
        todo=[s.pop()]
        while todo:
            v=todo.pop()
            for i in range(4):
                y=p[4*v+i]//4
                if y in s:
                    s.remove(y)
                    todo.append(y)
    return c

def genus(p):
    e=sum(a<b for a,b in enumerate(p))
    twice=2*component_count(p)-len(p)//4+e-faces(p)
    assert twice>=0 and not twice%2
    return twice//2

def path(vertices,inner=0):
    p=list(range(4*(vertices+inner)))
    for v in range(1,vertices):
        connect(p,4*v-3,4*v+3)
    return p

def involutions(L):
    if not L:
        yield ()
        return
    a=L[0]
    for choice in involutions(L[1:]):
        yield choice
    for i in range(1,len(L)):
        for choice in involutions(L[1:i]+L[i+1:]):
            yield ((a,L[i]),)+choice

def good(p,mark,b,back=True,root=True):
    if root and mark.count(0)!=1:return False
    for v,i in enumerate(mark):
        def match(port,c,z):
            dest=p[4*v+port]
            return (mark[dest//4],dest%4)==(c,z)
        if p[4*v]!=4*v:return False
        if i+1<b and not match(1,i+1,3):return False
        if back and i>0 and not match(3,i-1,1):return False
    return True

# Every pairing on the marked and two path ports. Port 2 is irrelevant to these local tests.
trials=hits=flex=0
for n in range(1,5):
    for b in range(1,5):
        for mark in product(range(b),repeat=n):
            if mark.count(0)!=1:continue
            labels=[4*x+z for x in range(n) for z in (0,1,3)]
            # The unique root must have a stub. Exclude its port zero from the enumeration.
            labels.remove(4*mark.index(0))
            for matching in involutions(labels):
                p=list(range(4*n))
                for e in matching:connect(p,*e)
                trials+=1
                if not good(p,mark,b):continue
                hits+=1
                assert sorted(mark)==list(range(b))
                assert all(p[4*x]==4*x for x in range(n))
                first=mark.index(0);last=mark.index(b-1)
                assert [mark[i//4] for i in circuit(p,4*first) if i%4==0]==list(range(b))
                flex+=int(p[4*first+3]!=4*first+3 or p[4*last+1]!=4*last+1)
print('Local proposals, accepted, free outer ports used',trials,hits,flex)
assert (trials,hits,flex)==(5172632,66,33)
# Without the distinct-root condition even a connected map admits two copies.
p=list(range(8))
connect(p,2,6)
assert component_count(p)==1 and good(p,[0,0],1,root=False) and not good(p,[0,0],1)
# Without the backwards check the second index can occur twice.
p=list(range(12))
connect(p,1,7);connect(p,2,10)
assert component_count(p)==1 and good(p,[0,1,1],2,back=False) and not good(p,[0,1,1],2)
print('Uniqueness needs the root count and both directions')
# The face notation is exactly the one in the printed example.
p=path(3)
assert list(circuit(p,0))[:5]==[0,1,4,5,8]
for perm,expect in [((2,1,0),[1,2,3]),((0,1,2),[1,2,1])]:
    graph=p+[a+12 for a in p]
    counts=[]
    for i,j in enumerate(perm):
        connect(graph,4*i,4*j+12)
        counts.append(faces(graph))
    g=genus(graph)
    print('Order, faces, genus',perm,counts,g)
    assert counts==expect and g==(3-counts[-1])//2
