"""Residues, both bands, scalar row parameters and the two final cuts."""
# The proof uses base two. Additional parameters exercise the general
# identities with odd primes and large integers.
if not __debug__:
    raise SystemExit("Run Python without -O to enable every check.")

from fractions import Fraction as F
from itertools import permutations, product
from math import comb


def recover(q, values, places):
    # Work in a single cyclic group. A sum arriving on each ray
    # is derived from its own terms or the total and the other terms.
    modulus = q**places
    total = sum(values) % modulus
    w = modulus//2 + 1
    out = []
    for j,v in enumerate(values):
        first = (w+v) % modulus
        second = (w+total) % modulus
        for k,a in enumerate(values):
            if j != k:
                second = (second-a) % modulus
        assert first == second
        out.append((first-w) % modulus)
    return out


def integer_read(q, values, bound):
    # A single bound is fixed over all assignments of the same table.
    assert all(abs(z) <= bound for z in values)
    places = 1
    while q**places <= 2*bound:
        places += 1
    modulus = q**places
    residues = recover(q, values, places)
    return tuple(r if 2*r < modulus else r-modulus for r in residues)


assert (18 % 5, 9 % 5) == (3, 4)
assert (27-3-4)//5 == 18//5+9//5 == 4 and 27//5 % 5 == 0
assert recover(5, (18, 9), 2) == [18, 9]
count = 0
for q, places, length in [(2, 3, 3), (3, 2, 3), (5, 2, 2), (2, 2, 4)]:
    modulus = q**places
    for values in product(range(modulus), repeat=length):
        assert recover(q, values, places) == list(values)
        count += 1
    # Signed representatives at the ambiguity threshold 2*bound.
    for values in product((-modulus, -modulus//2, -1, 0, 1, modulus//2, modulus),
                          repeat=length):
        assert integer_read(q, values, modulus) == values
        count += 1
# Exercise long signed sums with cancellation and an exact power-of-two bound.
for q, exponent in ((2, 140), (1000003, 7)):
    values = (q**exponent+q**2-1, -q**exponent, 1-q**2, -q-1)
    assert integer_read(q, values, 2*q**exponent) == values
print('One total, whole residues and centred integer recovery', count, 'small cases and two long sums')

# For a fixed direction, check the exact condition for copying every
# summand via its own support or the total and all other supports.
for m in (1, 2, 3, 4):
    for h in range(4):
        for supports in product(range(4), repeat=m):
            can_copy = all(max(z, min((h, *supports[:i], *supports[i+1:]))) >= h
                           for i, z in enumerate(supports))
            assert can_copy == (sum(z < h for z in supports) <= 1)

def check_transition(t, before, after, modulus):
    # At v=(1,0), the point on the line x+t*y=1 contributed by
    # site (x,y) is its radial projection (x,y)/(x+t*y).
    rays = [[], []]
    for sign, row in ((-1, before), (1, after)):
        for x,y,value,positive in row:
            assert x+t*y >= 1
            assert y == 0 or positive == (y > 0)
            den = x+t*y
            offset = y/den
            assert x/den == 1-t*offset and 0 < 1/den <= 1
            # Positive terms change by new - old. Negative terms use old - new.
            rays[positive].append((abs(offset), sign*value if positive else -sign*value))
    # In units of the length of (-t,1), a path from the destination
    # to both tips has exactly the length of the wire returned.
    cost = F(0)
    for side in rays:
        side.sort()
        last = F(0)
        for at,_ in side:
            cost += at-last
            last = at
    assert cost == sum(max((p for p,_ in side),default=0) for side in rays)
    ends = set()
    for initial in range(modulus):
        results = []
        for side in rays:
            u=initial
            for at,contribution in side:
                u = (u + contribution) % modulus
            results.append(u)
        assert results[0] == results[1]
        ends.add(results[0])
    assert ends == set(range(modulus))
    return (results[0]-initial) % modulus


def ray_block(intervals, group, chosen, m, weights):
    # Each triangle has vertices O,(1+l,-1),(1-r,1).
    # For the direction (1,t), neither remote vertex works iff l<t<r.
    total=sum(weights)
    A = {i for i,c in enumerate(group) if c == chosen}
    B = set(range(len(group))) - A
    cuts = sorted({x for pair in intervals for x in pair})
    sample = [cuts[0]-1] + [(l+r)/2 for l,r in zip(cuts,cuts[1:])] + [cuts[-1]+1]
    rows = []
    target = sum(weights[i] for i in A) % m
    for t in sample:
        first = all(not (intervals[i][0]<t<intervals[i][1]) for i in A)
        row = [] if first else [(F(1),F(0),total,False)]
        for i in A if first else B:
            l,r = intervals[i]
            v = weights[i] if first else -weights[i]
            assert t<=l or t>=r
            row.append((1+l,F(-1),v,False) if t<=l else (1-r,F(1),v,True))
        assert sum(w for _,_,w,_ in row)%m == target
        rows.append(row)
    assert all(not pos for _,_,_,pos in rows[0])
    assert all(pos for _,_,_,pos in rows[-1])
    recovered = sum(check_transition(t,left,right,m)
                    for t,left,right in zip(cuts,rows,rows[1:])) % m
    assert recovered == target
    return len(cuts)


def check_rays():
    runs=turns=0
    cases=[[(0,1),(1,2),(2,3),(4,6)], [(-4,-2),(-3,0),(0,1),(1,4),(2,5)],
           [(-6,-5),(-3,-1),(0,1),(2,3),(4,5),(5,6)]]
    for raw in cases:
        intervals=[(F(a),F(b)) for a,b in raw]
        w=[(-1)**i*(i+1)**3 for i in range(len(raw))]
        for flags in product((False,True),repeat=len(raw)):
            if any(flags[i]!=flags[j] and max(a,c)<min(b,d)
                   for i,(a,b) in enumerate(raw) for j,(c,d) in enumerate(raw)):
                continue
            for m in (2,4,6,9,17):
                turns+=ray_block(intervals,flags,True,m,w)
                runs+=1
    assert turns>runs
    # Three expressions in sequence. One repeated pair of sites does not
    # span the target. Verify both changes for every assignment modulo 8.
    for a,b in product(range(8),repeat=2):
        z=(a+b)%8
        left=[(F(1),F(-1),z,False)]
        middle=[(F(1),F(1),a,True),(F(2),F(-1),b,False)]
        right=[(F(0),F(1),z,True)]
        assert check_transition(F(0),left,middle,8)==a
        assert check_transition(F(1),middle,right,8)==b
    print(runs,'partial sums and',turns,'changes of interval. 64 three-expression assignments.')
check_rays()

# Rows of the map from powers to the basis vector at the target vertex.
for q in (2,3,5,7,11):
    M = [[(int(k == 0) - comb(q-1,k)*(-a)**(q-1-k))%q
          for k in range(q)] for a in range(q)]
    for z in range(q):
        assert [sum(c*pow(z,k,q) for k,c in enumerate(row))%q for row in M] == [
            int(z==a) for a in range(q)]
    for n in (1,2,3):
        assert {sum(t) for t in product(range(q),repeat=n)} == set(range(n*(q-1)+1))
print('Field-index power readout and degree counts for q=2,3,5,7,11.')

# §10.3. Vertical segments, triangular controller and exact endpoint tests.
def vertical_geometry():
    count=0
    for B in (16,17,31,256):
        H=E=256**6000
        g,w,span = F(1,B**200),F(1,B**250),B**121
        assert span/w==B**371 and w/(2*g)<=F(1,2*B**50)
        assert (1+span+g)/(2*g)<=B**330
        assert 2*(g+F(1,span**2))+F(3+2*B**742,B**900)<=F(3,B**158)
        tiny=F(1,B**5996)
        for s,a in product((F(1),F(4,3),F(2)),(-4,-1,0,F(1,2),1,2,3,4,5,6)):
            r=s*a*g
            k1=H*max(r,0)
            triangle=max(-3*E*s,3*E*s,-4*E*r)
            assert triangle>=E*(abs(s)+max(0,-r))>=B**6000*(abs(s)+max(0,-r))
            if r>=g*s/2:
                assert k1>=H*g*s/2>B**4
            if r<=g*s/2:
                assert r+tiny<g*(s-tiny)
            count+=1
    return count

print('Vertical support and packet cutoffs:',vertical_geometry())

# At s=1 the lower station supplies the output on negative rays.
# On positive rays use the second share and the signed quotient.
for N in (16,17,31,256):
    m=N//8
    R=(N-m+9)**40
    H=R**6000
    assert R>N and H>=N*R**5000
    for r in (-N,-1,F(-1,H),0,F(1,H),1,N):
        below,above=1-H*r,1+H*r
        assert max(below,above)>=1 and (above>=1 if r>=0 else below>=1)

# Permuting the word, then using the two terms of the product identity.

def permute(p,Y):
    result=[None]*len(Y)
    for j,i in enumerate(p):
        result[i]=Y[j]
    return tuple(result)

assert permute((1,0),(0,1))==(1,0)
assert permute((1,0),(1,4))==(4,1)
for Y,p in product(product(range(2),repeat=3),permutations(range(3))):
    b=permute(p,Y)
    inverse=tuple(p.index(i) for i in range(3))
    for u in product(range(2),repeat=3):
        lower=tuple((i-j)%2 for i,j in zip(b,u))
        first=permute(p,tuple(i*j for i,j in zip(Y,permute(inverse,u))))
        # One multiplication, with u on both sides before the fork.
        assert tuple((i-a*x)%2 for i,a,x in zip(first,lower,u))==u
for p in permutations(range(3)):
    Y=(1,4,2)
    b=permute(p,Y)
    inverse=tuple(p.index(i) for i in range(3))
    for lower in product((-1,0,2),repeat=3):
        u=tuple(i-j for i,j in zip(b,lower))
        for v in product((-2,0,3),repeat=3):
            first=permute(p,tuple(i*j for i,j in zip(Y,permute(inverse,v))))
            assert [x*y for x,y in zip(u,v)]==[x-a*y for x,a,y in zip(first,lower,v)]
print('Permutation and separated products verified.')

# Test the total allowed loss at every vertex, including the smallest field.
for q,m,b in product([2,3,5,1000003],[1,2,37],[1,9,256]):
    eps=F(1,b)
    delta=eps/(2*m*(q-1))
    assert delta>0 and m*(q-1)*delta+eps/2==eps
print("Sum of the degree losses and the comparison tolerances OK.")


def powers_and_masks(q):
    # In the binary square, the two arguments are individual positions.
    # Larger prime fields are retained as checks of the degree formulas.
    B = 2**100
    assert all(q % p for p in range(2,min(q,1001))) and 1001**2 > q
    eta, gamma, sigma, zeta = (F(1,B**d) for d in (2,60,45,40))
    chi = F(1,B**12)
    v = gamma*(1+sigma)
    tau = F(1,2**50)
    lam = gamma*sigma/(tau-gamma)
    assert (1-lam)*gamma+lam*tau == v and 0 < gamma < v < tau
    if q==2:
        assert gamma + 12*tau**5 + 32*tau**31 < F(1,2*B)
        assert (8*q+q*q)*gamma**2 + F(4,B**120) + 2*gamma*(gamma+F(1,B**120)) <= F(32,B**120)
        assert eta/4>2*chi and 12*chi<eta/8 and B**20*eta/8>B**4
        assert F(1,B**5996)<eta/8 and 10*B**120<B**130
        assert 4*sigma<eta*chi**2==F(1,B**26)
    else:
        assert 7*gamma + 2**26*tau**5 + 2**60*tau**31 < F(1,2*B)
        assert (8*q+q**2)*gamma**2 + F(56,B**120) + 28*gamma*(gamma+F(1,B**120)) <= F(2**60,B**120)

    cells = (q-1)*B**12
    def line(t, d):
        assert 0 <= d < cells
        a = 1+d*chi
        first = 1-2*q*eta
        y = first-eta+d*chi*first+d*(d-1)//2*eta*chi**2
        return y+(t-a)*(first+d*eta*chi)

    def psi(t):
        return line(t,max(0,min(cells-1,(t-1)//chi)))

    # Cells just touching either endpoint are allowed. Use both neighbours.
    left=(eta/4 if q==2 else 2*eta)//chi-1
    for d in (left,cells//2,cells-1-left):
        a = 1+d*chi
        for x,y in ((-2,3),(-1,1),(0,0),(1,0),(2,1),(3,3)):
            t=a+x*chi
            assert psi(t)-line(t,d)==y*eta*chi**2
        assert psi(a-chi)-line(a-chi,d)==eta*chi**2
        assert psi(a+2*chi)-line(a+2*chi,d)==eta*chi**2
        assert (1-sigma)*eta*chi**2>zeta
        for i in ((2,) if q==2 else (2,3,q)):
            for tx,ty in product((a-chi,a,a+chi,a+2*chi),repeat=2):
                t=(tx+(i-1)*ty)/i
                assert abs(tx/(i*t)-F(1,i))<=3*chi/4<chi
        if q==2:
            # A strict test against the line at the mean. Include exact
            # equality at the threshold and points on both neighbours.
            for t,dx in product((a,a+chi/2,a+chi),(0,chi/2,chi,3*chi/2,2*chi)):
                sx,sy=t-dx,t+dx
                excess=psi(sx)+psi(sy)-2*psi(t)
                assert excess==psi(sx)-line(sx,d)+psi(sy)-line(sy,d)>=0
                if excess<eta*chi**2:
                    assert abs(sx-t)==abs(sy-t)==dx<3*chi/2
                    assert a-chi<sx<=sy<a+2*chi
                    assert abs(sx/(sx+sy)-F(1,2))==abs(sx-sy)/(4*t)<3*chi/4
                if t==a and dx==chi:
                    assert excess==eta*chi**2
    if q==2:
        tx,ty=F(3,2),F(13,8)
        assert tx/(tx+ty)==F(12,25)==F(1,2)-F(1,50)
    else:
        assert F(2,1)/(2+2*F(9,4))==F(4,13)==F(1,3)-F(1,39)
    step=F(1,B**8)
    assert 7*q*step+3*chi<eta and 7*q*step<eta/2
    assert 3*q*q*chi<step/2 and B**20*step/2>B**4
    assert psi(0)==-eta
    k = q
    assert all(pow(x,k,q) == x % q for x in (-q-2,-1,0,1,3,q-1,q+1))
    assert 3*q*q*sigma < zeta
    edge=F(1,4*B**20)
    for t in (0,1-gamma,1-gamma/2,1,1+edge,1+chi/2,1+eta,1+2*eta,
              F(q+1,2),q-2*eta,q-eta,q-edge,q,q+gamma/2,q+gamma):
        if q == 2:
            clauses = gamma*psi(t), gamma*B**20*(t-1), gamma*B**20*(2-t)
        else:
            clauses = gamma*psi(t), psi(1)*(t-1+gamma), psi(q)*(q+gamma-t)
        depth = max(0,min(clauses))
        if t == 0:
            assert clauses[1] < min(clauses[0],clauses[2])
        if 1 <= t <= q:
            assert (1-3*q*eta)*t <= psi(t) <= t
        if q == 2:
            assert depth == gamma*min(max(0,psi(t)),B**20*max(0,min(t-1,2-t)))
            if t in (1+edge,2-edge):
                assert depth == gamma/4
            if 1+2*eta <= t <= 2-2*eta:
                assert depth == gamma*psi(t)
        elif 1 <= t <= q:
            assert depth == gamma*psi(t)
        elif t < 1:
            assert depth == max(0,clauses[1])
        else:
            assert depth == max(0,clauses[2])
        s = k*t
        phi = max(0,min(k*psi(t),q/eta*(s-k*(1+eta)),q/eta*(k*(q-eta)-s)))
        assert 0 <= phi <= max(0,s)
        if 1+2*eta <= t <= q-2*eta:
            assert phi == k*psi(t)
            for slope in (2*gamma,B**120):
                r = s*slope
                theta = (1-sigma)*k*psi(t)-sigma*r/B**120
                assert theta+zeta >= (1+sigma)*phi and r >= v*phi
        if t <= 1+eta or t >= q-eta:
            assert phi == 0


def allocation():
    # Check the fixed break at the middle of the word.
    # First check the numerical prerequisites at the stated minimum J,
    # using exponents so neither the table nor even m has to be built.
    for J,t in ((100000,272),(2**17,272),(2**18,288)):
        H,b=J*t,2**t
        assert b>=max(2**200,(2000*J)**2) and J<=2**(t//16)
        assert b>2**35*H>2*H and J*t>=4*t+7
        nu=512_000_000*H
        assert 2*H<=nu<2**29*H<b//64 and 5*nu<b*b//2
        # Each auxiliary sum has at most m^38003 terms of size < 2 Gamma.
        assert 2+nu+38003*H<2**35*H<b
    switches=0
    # Small powers exercise both sides of the switch. The other bases
    # test the same exponent bookkeeping as an independent comparison.
    for q,J,t in ((2,6,100),(2,12,108),(1000003,6,8),(1000003,12,9)):
        b=q**t
        m=b**J
        H,N=(m-1).bit_length(),m*b*b
        assert 2**(H-1)<m<=2**H and b>2**35*H>2*J*t
        for j in (m,N//2-1,N//2,N-1):
            # d counts retained positive degrees of a displacement.
            early=2*j<N
            d=0 if early else m-1
            K,r=m+d,m+3*d
            e,nu=(1,1) if early else (2*J*t,512_000_000*H)
            assert e<=nu and K-d==m and m<=K<=r<4*m
            assert (r==m if early else r==2*K-1)
            assert nu==(1 if early else 8*32*2_000_000*H)
            if q==2 and not early:
                assert nu==8*32*2_000_000*J*t and nu<b//64
                assert e==2*H and 1+nu+38003*H<b
            power=r*nu                              # log_q Lambda
            assert power<=j and 2*power<N
            if early:
                assert 2*(N-j)>N>2*m and power==m and e==1
            else:
                assert 2*j>=N and power<4*m*nu<N//2
                assert 8*d>=r+2
            if q==2:
                # Check T_R separately from ordinary T_i. Using the smaller
                # T_R for all ordinary rows would fail at large late m.
                Qrow=2_000_000*H
                Nstar,Dstar,Cstar=28*Qrow,30*Qrow,32*Qrow
                TR=r*Cstar+(r-d)*nu
                ceiling=r*(Cstar+nu)
                uj=N-j+2**128+1
                assert TR<=ceiling<N and 0<=power<=j
                assert 1+Nstar+TR-power<(r+2)*Cstar-d*nu
                assert 16*((r+2)*Cstar-d*nu)<=uj
                assert TR-power==r*Cstar-d*nu
                # For powers of two these exponent checks are exact.
                assert 1+Nstar+Qrow<=Dstar and Dstar+4<=Cstar
                assert 1+2*r.bit_length()+e<=Qrow
                for i in (1,r//2,r-1):
                    Ti=nu+Qrow+(i-1)*(nu+Dstar)
                    assert Ti<=i*(nu+Dstar)<=ceiling
                    assert 1+Nstar+Ti<=i*(nu+Dstar)
                if not early:
                    assert Ti>TR and TR<r*Cstar+r*nu
                    # A second shift at the lowest retained degree would
                    # use a row below order m.
                    assert K-(d+1)==m-1
            switches+=1
    return switches


def intervals(parts):
    """Coalesce closed intervals and verify no positive-length overlap."""
    out = []
    for lo,hi in sorted(parts):
        assert 0 < lo < hi
        if out and out[-1][1] == lo:
            out[-1] = out[-1][0],hi
        else:
            assert not out or out[-1][1] < lo
            out.append((lo,hi))
    return out


def check_bands(q,t,J):
    """Whole translated cells, including mixed shifts and shared endpoints."""
    b,m = q**t,q**(t*J)
    assert (q==2 or q>8) and m > 200*q*b*b
    # Three cells suffice to test all combinations at t=1 and t=2.
    edges = [1,F(q+2,3),F(2*q+1,3),q]
    e = 2*J*t
    assert q**e==m*m
    lo,hi=F(1,8*q*m*b),2*b
    if q==2:
        s0=F(1,32*m*b**3)
        end=m*m*s0
        assert end==F(m,32*b**3) and s0<lo<hi<end
        # Every bit uses a period inside the same arithmetic interval.
        for d in range(e):
            left=2**d*s0
            t0=(end+2*left)/4
            assert left<=t0<=(end+left)/2<=2*t0<=end

    else:
        # Additional bases only test the older cell dilation identities.
        c0=min(e-1,2*t)
        vmin,vmax=-t-1,J*t+t+1
        assert c0==2*t and vmax+t<=e-1-c0
    margin = F(1,m**160)  # B^(-4) with the worst allowed B=m^40
    rho = F(1,m**400)
    xi = (F(1,q)-margin)/m
    beta = F(1,q)-(m-1)*xi+3*rho
    assert margin/m < beta-F(1,q*m) < 2*margin
    assert 2*q*m*b*margin < F(1,m**100)
    cases = 0
    for shifts in product(range(-t,t),repeat=3):
        cells = [(F(q)**u*a,F(q)**u*z) for u,a,z in zip(shifts,edges,edges[1:])]
        # At both closed endpoints allow the read to extend past the cell.
        for a,z in cells:
            for l,s in product((a,z),(xi,beta)):
                y=l*s
                W=32*m*y+m**10*min(y-a/(q*m),z/(q*m)-y)
                assert W>=(32*m-1)*y>=16*m*y
        if q==2:
            # The late interval is identical for every shift list.
            assert all(lo<l*s<hi for l in (F(1,b),b)
                       for s in ((F(1,2)-margin)/(4*m-3),F(1)))
            cases+=1
            continue
        # e>1. Actually build the union. Interior is tested after joining
        # the cells, since a valid point can land on a shared boundary.
        full = intervals((F(q)**(d-c0)*a/(q*m),F(q)**(d-c0)*z/(q*m))
                         for d in range(e) for a,z in cells)
        assert 1/full[0][0] <= q*m*b**3
        assert any(a < lo and hi < z for a,z in full)
        total = F(1)
        for a,z in full:
            total *= z/a
        assert total == q**e
        # For every cell, the exponent v-shift selects a digit d even
        # at the two extreme v. The larger closed interval supplies slack.
        for v,shift in product((vmin,vmax),shifts):
            d = v-shift+c0
            assert 0 <= d < e and d-c0+shift == v
        assert F(q)**vmin < q*m*lo and q*m*hi < q**(vmax+1)
        cases += 1
    return cases


def support_reads(q,m,r,rho,last):
    step=(last-1-rho)/r
    assert step >= F(1,8*q*m) and 3/step <= 16*q*m
    count = 0
    for n in sorted({1,(r+1)//2,r}):
        old=1+rho+(n-1)*step
        new=1+rho+n*step
        assert 1 < old < new < 2 and new-old == step
        for ell,X in product((-1,0,1),(-2,-1,0,F(1,2),1,F(3,2),3)):
            s = old*ell+X*step
            psi = 3*max(0,ell)
            G = 3/step*max(0,s-old*ell)
            if ell == 1:
                assert G/psi == max(0,X)
            # |ell| <= 2 M^2 |P|, and Z dominates the following bound.
            good = 48*q*m*max(abs(s),abs(ell))
            u = good if s >= new*ell else 0
            v = good if s <= new*ell else 0
            if s >= new*ell:
                assert u >= G >= psi
            if s <= new*ell:
                assert v >= psi >= G
            assert max(min(u,G),min(v,psi)) == max(G,psi)
            count += 1
    return count


def geometry(q,m,d,B):
    # Use the final fraction of the selected interval. Extra bases and
    # intermediate orders are tests of the geometric inequalities only.
    assert q >= 2 and B >= q and 0 <= d < m
    K,r=m+d,m+3*d
    assert K-d==m and K<=r<4*m
    tau,chi,delta,rho = F(1,q),F(1,B**12),F(1,B**50),F(1,B**10)
    xi = (tau-F(1,B**4))/r
    beta = tau-(m-1)*xi+3*rho
    assert F(1,8*q*m) < xi <= beta < 2
    H0,M = B**5000,B**210
    Z,V = (m*M)**60,32*(q-1)*m
    assert Z >= H0 and 96*q*m*M*M <= Z
    assert V > 8*q*m and Z > 2*V
    assert 16*q*m*(1+4*M*M) <= (m*M)**35
    # At V only the angular projection on I_x matters. In the binary
    # case 3/step <= 3*r/(1-2*rho). The other bases are stress tests.
    # Use the full angular allowance and the last possible cut.
    assert 3*(q-1)*r/(1-2*rho)<16*(q-1)*m
    assert 16*(q-1)*m*(1+2*delta)<=V
    if q==2:
        # V=32m is the inner demand, the final site reaches further.
        positive=V+m**10
        negative=V-m**10
        assert V==32*m and V*xi>1
        assert negative < 0 and V<=positive<=2*m**10<=Z
        assert (positive-negative)-abs(negative)==positive
    assert 2*(1+B**130)*B**218 < H0
    assert 3*q*chi*B < F(1,B**8)
    assert 2**15*q*B.bit_length() < B**4
    # Stress the displacement inequalities with a larger rational error.
    eps = rho/(100*m)
    assert (2+2*M*M)*100*m*B**10 <= Z and r*eps <= rho/10
    assert 18*q*M*M < H0 and eps+F(2*M*M,H0) < F(1,3*q)
    # Actual input and output slope endpoints for an extremal pair.
    g,w = F(1,B**200),F(1,B**250)
    a,b = -g,g
    assert w/(b-a) <= delta
    c0 = a+(1-tau-2*chi)*(b-a)
    c1 = a+(1-tau+2*chi)*(b-a)
    assert c0 < (tau+chi)*(a-w)+(1-tau-chi)*b
    assert (tau-chi)*a+(1-tau+chi)*(b+w) < c1
    assert a < c0 < c1 < b
    theta0=1+rho
    last=(b-a)/(c1-a)
    step=(last-theta0)/r
    assert theta0<last<2 and 1-tau-rho>F(1,3)
    assert (1+2*delta)*xi+2*eps<(tau-4*rho)/r<=step*(1-tau-rho)
    if q==2:
        assert 2-rho<=last<2 and r*step>=1-2*rho
    reads=support_reads(q,m,r,rho,last)
    for slope in (a-w,a,c0,(c0+c1)/2,c1,b,b+w):
        ratio = (slope-a)/(b-a)
        psi = 3*max(0,ratio)
        if slope <= a:
            assert -delta <= ratio <= 0 and psi == 0
        elif slope >= b:
            assert 1 <= ratio <= 1+delta and theta0*ratio >= 1
        else:
            assert abs(1-ratio-tau) <= 2*chi
            assert psi >= 1 and last*ratio <= 1
            assert (last*ratio==1)==(slope==c1)
            if q==2 and slope==c0:
                assert 2*ratio < 1  # The old segment misses D here.
            for left,right in product((a-w,a),(b,b+w)):
                assert abs((right-slope)/(right-left)-tau) <= 2*chi+w/(b-a)

    def E(n):
        return 1-tau-rho+n*eps

    def maximum(n,mu):
        return 1-m*xi+rho-n*eps+mu*xi

    # The outer permutation displaces s by less than chi. Check the
    # two actual slope endpoints. Each local multiplier A^k or x A^k
    # has a single holding support, independently of k.
    endpoints = 0
    for s,ratio in product((1-chi,1+chi),((c0-a)/(b-a),(c1-a)/(b-a))):
        ell = s*ratio
        assert 3*ell >= s and E(r)>F(1,3)
        assert min(s-ell,ell) > F(1,3*q)
        assert last*ell<=s and (last*ell==s)==(ratio==(c1-a)/(b-a))
        assert ell-eps >= E(r)
        for n in sorted({K,(K+r)//2,r}):
            for k in sorted({0,d//2,d}):
                i=n-k
                assert i>=m
                if i==r:
                    assert k==0 and n==r and last*ell<=s
                    assert s<maximum(i,i)
                else:
                    assert s+eps<maximum(i,i) and ell-eps>E(i)
                    assert s+eps+i*eps-i*xi<1+rho-m*xi
                endpoints+=1

    transitions = 0
    for n in sorted({1,m,K,r}):
        theta = theta0+n*step
        for f in sorted({0,n//2,n-1}):
            # The low side of the formal cut cannot reach the current
            # high side when multiplied by the earlier S coefficients.
            assert (theta-(theta0+f*step))*E(f) >= (n-f)*(tau-4*rho)/r
            assert (n-f)*((1+2*delta)*xi+2*eps) < (theta-(theta0+f*step))*E(f)
            if f:
                assert (theta0+f*step)*E(f) >= 1-tau-rho+f*xi
            else:
                assert E(0)/(1+delta) > 1-tau-2*rho
        # The full row count n, rather than the capped tag, sets
        # the horizontal threshold, including when n exceeds m.
        k=min(m,n)
        assert E(n)-eps==E(n-1)
        assert 0<k<=m and k-1<=min(m,n-1)
        assert maximum(n,n)-xi+eps==maximum(n-1,n-1)
        if n>m:
            assert maximum(n,n)>maximum(n,k)
        for f in sorted({0,n//2,n-1}):
            assert maximum(n,n)-(n-f)*xi+(n-f)*eps==maximum(f,f)
            remaining=maximum(n,n)-(n-f-1)*xi-beta
            assert remaining==1-tau-2*rho+f*xi-n*eps
            assert remaining<(theta0+f*step)*E(f)
            assert max(0,k-(n-f))<=min(m,f)
            transitions+=1
    return reads,endpoints,transitions


# The polynomial Frobenius identity is valid before specializing
# the indeterminates to field-valued signals.
for prime in (2,3,5,7):
    assert all(comb(prime,a) % prime == 0 for a in range(1,prime))
    for u,star in product(range(prime), repeat=2):
        assert (star**prime+(u-star)**prime) % prime == u
for prime in (2,1000003):
    powers_and_masks(prime)
print(allocation(),'degree and terminal budget endpoints checked.')
print(sum(check_bands(q,t,J) for q,t,J in ((2,1,11),(2,2,8),(11,1,8),(11,2,6),(1000003,1,6))),
      'shift lists checked against both high-digit band constructions.')
# The local inequalities also hold with smaller B for early positions.
# Test that stronger regime to avoid huge powers of m in these local tests.
cases = [geometry(q,q**e,q**a-1,max(100,q)) for q in (2,3,5,1000003)
         for e in (2,6,24) for a in (0,e//2,e)]
reads,ends,steps = map(sum,zip(*cases))
print(reads,'conditional supports,',ends,'target endpoints and',
      steps,'scalar tag transitions verified.')


def oriented_terminal():
    """Records are fixed by the two signed lists. Reverse the local slope,
    leave the digit and residue sites on the horizontal axis, then undo
    the change on the ordinary reading triangle.
    """
    count = 0
    for m, B in product((2, 4, 16), (16, 32)):
        chi, rho = F(1, B**12), F(1, B**10)
        gap, width = F(1, B**200), F(1, B**250)
        for lo, hi in ((-gap, gap), (-1, 3), (-2, gap), (-gap, 2)):
            lo, hi = F(lo), F(hi)
            beta = F(1, 2)+2*chi
            alpha = 1-beta
            physical = (lo+(hi-lo)*alpha, lo+(hi-lo)*beta)
            assert (F(1,2)+chi)*(1+width/(hi-lo)) < beta
            assert 2*F(1,B**50)<chi/4 and 3*chi/4+chi/4<2*chi
            assert (1-chi)*alpha>=F(1,2)-3*chi
            for forward in (True, False):
                x, y = (lo, hi) if forward else (hi, lo)
                def second(s, t):
                    return (t-x*s)/(y-x)

                def mirror(s, t):
                    return (t-lo*s)/(hi-lo) if forward else (-t+hi*s)/(hi-lo)

                assert tuple(sorted(x+z*(y-x) for z in (alpha,beta))) == physical
                for slope in (lo-width, lo, *physical, hi, hi+width):
                    ell = second(1, slope)
                    assert ell == mirror(1, slope)
                    assert (alpha <= ell <= beta) == (physical[0] <= slope <= physical[1])
                    if slope in physical:
                        assert (ell == beta) == (slope == physical[int(forward)])
                for d in (0, m-1):
                    r = m+3*d
                    end = 1/beta
                    step = (end-1-rho)/r
                    previous = end-step
                    factor = 3/step
                    assert 3 < factor <= 16*m
                    for edge in (alpha, beta):
                        lam = end*edge
                        assert lam == (1 if edge == beta else end-1)
                        assert end/3 <= lam <= 1
                        # R and N are sites in the original coordinates.
                        R = (-3*x/(y-x), 3/(y-x))
                        N = (factor*(lam+previous*x/(y-x)), -factor*previous/(y-x))
                        assert tuple(N[j]+factor*previous*R[j]/3 for j in (0,1)) == (factor*lam,0)
                        assert 1/(factor*lam)+previous/(3*lam) <= 1
                        # The argument for A uses the label segment of
                        # length 32m together with its original holding.
                        # On an interior input ray the endpoint D alone
                        # fails the required inequality. The R projection
                        # vanishes and both terminal N projections fit.
                        for t in (x, x-width/2 if forward else x+width/2):
                            ell = second(1,t)
                            assert -F(1,B**50) <= ell <= 0
                            assert R[0]+R[1]*t <= 0
                            assert 1 < N[0]+N[1]*t <= 32*m
                        # A constant 1 here would use the wrong boundary
                        # in the second terminal triangle.
                        if edge == alpha:
                            assert lam < 1 and end*alpha == lam
                        for s, t in product((-1,0,1,F(3,2)),
                                            (*physical, F(0), lo, hi, -lo, -hi)):
                            ell = second(s,t)
                            assert ell == mirror(s,t)
                            root = R[0]*s+R[1]*t
                            above = N[0]*s+N[1]*t
                            assert root == 3*ell
                            assert above == factor*(lam*s-previous*ell)
                            assert above-root == factor*end*(edge*s-ell)
                            assert (above >= root) == (ell <= edge*s)
                            assert max(0,above,root) >= max(s,0)
                            count += 1
                        for s in (F(1),F(1,2),F(2)):
                            t = s*(x+edge*(y-x))
                            assert second(s,t)==edge*s
                            assert N[0]*s+N[1]*t == R[0]*s+R[1]*t
    return count


def shared_label():
    """A label is recovered at the speed site from the one total.
    The two sector choices on the first bit give the same rule.
    """
    terms = (5, 1, 7, 6)
    assert sum(terms) == 19 and sum(terms)%4 == 3
    assert sum(terms)-sum(terms[i] for i in (0,1,3)) == 7
    assert 4*sum(a//4 for a in terms)+sum(terms)%4 == 15
    assert 15-(5+1+6) == 3 != terms[2]
    count = 0
    # Two active ranks and three omitted ranks. An omitted rank has a
    # zero first bit but can carry a nonzero mask.
    for bits in product((0,1),repeat=4):
        # In each branch the physical slots are (low, high). Only
        # the negative branch interchanges the two factors, so its
        # high slot supplies the first bit before the permutation.
        plus, minus = bits[:2], bits[2:]
        first = (0,bits[0],0,bits[3],0)
        assert (first[1],first[3]) == (plus[0],minus[1])
        assert first[0]==first[2]==first[4]==0
        for total, *tail in product(range(4),repeat=5):
            labels = ((total-sum(tail))%4,*tail)
            values = [4*z+a for z,a in zip(first,labels)]
            assert sum(values)%4 == total
            for j, label in enumerate(labels):
                other = sum(labels[:j])+sum(labels[j+1:])
                assert (total-other)%4 == label
                missing = sum(values[:j])+sum(values[j+1:])
                assert sum(values)-missing == values[j]
                count += 1
    return count


print(oriented_terminal(), 'terminal support comparisons in both orders.')
print(shared_label(), 'label and integer recoveries from a single total.')


# Common endpoint estimate on both orders of the two cells.
for B in (16,17,32):
    chi,delta,g,w,Z=F(1,B**12),F(1,B**50),F(1,B**200),F(1,B**250),B**5000
    assert 8*delta<chi and w/g==delta and 5*(1+B**130)<=Z*w
    for a,b in ((-g,g),(g,-g),(-B**121,g),(B**121,-g)):
        d=abs(b-a)
        assert d>=2*g
        for s in [2,3,4]:
            for sx in (-F(5,Z),0,F(1,2),F(s,2),s,s+F(5,Z)):
                sy=s-sx
                def endpoints(u,c):
                    if abs(u)<=F(5,Z):
                        return (-F(5,Z),0,F(5,Z))
                    return (u*c,u*(c+(-1 if c<0 else 1)*w))
                for rx,ry in product(endpoints(sx,a),endpoints(sy,b)):
                    ell=(rx+ry-a*s)/(b-a)
                    assert d*abs(ell-sy)==abs(rx+ry-a*sx-b*sy)<=4*s*w
                    assert abs(ell-sy)<=2*delta*s<chi*s/4
                    if abs(sy/s-F(1,2))<=chi:
                        assert abs(ell/s-F(1,2))<=2*chi
                    if abs(ell/s-F(1,2))<=2*chi:
                        assert abs(sx-F(s,2))<=12*chi
    for x,z in ((0,1),(F(1,16),1),(F(1,2),F(7,8)),(1,1)):
        assert B**12000+(1-z)**2<=B**12000+(1-x)**2
print("Both orders of the endpoint test and the triangle side lengths checked.")
