"""Integer reconstruction, carry representatives and support functions."""
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from itertools import product

for z, shares, carry in [(75, (609,300,200), -1), (325,(24,45,40),1)]:
    assert z % 25 == 0 and (z // 25) % 5 == 3
    assert (34 + z) % 125 == 109
    assert 34 == sum(shares) + carry*625 - z - 375
assert 484 - 83 - 375 == 26 and 34 + 83 + 375 == 492
for u,v in product(range(125),repeat=2):
    w = (117-u-v)%125
    assert ((u-8)%125+v+w)%125 == 109
for shares, u in [((9,0,0),1), ((20,14,0),0), ((24,20,15),-1)]:
    assert sum(shares)+25*(3+u) == 109
for M in range(3,32):
    assert max(len(set(range(r,3*M-2,M))) for r in range(M)) == 3
for size in (3,4):
    # Try every independent choice of a section with values in [0, 2M).
    sets = [[k+b*size for k,b in enumerate(bits)]
            for bits in product((0,1),repeat=size)]
    for A,B,C in product(sets,repeat=3):
        sums = {a+b+c for a,b,c in product(A,B,C)}
        assert len(sums) >= 3*size-2
        assert max(sum(s % size == r for s in sums) for r in range(size)) >= 3
print('Integer reconstruction, carries and choice of representatives OK')

from math import prod,comb
from collections import Counter

for m,h in [(1,1),(2,2),(2,3),(3,2)]:
    d=2*m*h
    groups=Counter(tuple(sum(bits[i*2*m:(i+1)*2*m]) for i in range(h))
                   for bits in product([0,1],repeat=d))
    for r, size in groups.items():
        assert prod(comb(2*m,k) for k in r)==size
        if sum(r)>=m:
            assert sum(2*m-k for k in r)<=d-m
        else:
            assert all(2*m-k>m for k in r)
    if (m,h)==(2,2):
        assert groups[(1,1)]==16 and groups[(1,0)]==4

pair = (34, 34)
for increment, expected in [(75, 109), (375, 484)]:
    pair = pair[0], pair[1] + increment
    assert pair == (34, expected)

for w,e1,e2,j,z in ((-16,300,200,75,484),(649,45,40,325,734)):
    assert w+e1+e2==z==34+j+375 and (34+j)%125==109
assert 34+83+375==492 and 484-83-375==26

for lower,carry in [([9,0,0],1),([20,14,0],0),([24,20,15],-1)]:
    assert 34 == sum(lower)+25*carry
    assert (34+75-sum(lower))//25 % 5 == (3+carry)%5

assert 34+83-8==34+75==109 and 109+375==484
for y,label in [(34,(1,0)),(39,(0,1))]:
    assert (39-y,y-34)==tuple(5*k for k in label)

# One carry at the first share. The lower shares can be repeated.
u = ((34-59)//25)%5
assert u==4 and (4-u)%5==0 and (4+3+0)%5==(3+u)%5
for q in (2,3,5,7,11):
    for u,t,b,c in product(range(q),repeat=4):
        a=(u+t-b-c)%q
        x=(a-u)%q
        assert (x+b+c)%q==t and (x+u)%q==a
