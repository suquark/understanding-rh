# A guide to the prime sum estimate

[Version 2](ordinary-rh.pdf) · [Notation](ordinary-rh.pdf#page=3) · [Outline](ordinary-rh.pdf#page=6) · [Theorem dependencies](ordinary-rh.pdf#page=162) · [Worked examples](EXAMPLES.md)

For which dilations $s$ does the weighted sum over primes $X\lt sp\le2X$ exceed its bound? The proof limits the total length of the exceptional intervals on the $\log s$ axis. It does so by comparing two estimates on the same integer coefficient tables. Recovering the digits of an integer gives a lower bound on the cost of producing a table. Each prime in the sum contributes a saving in an upper bound for that cost. If the exceptional intervals covered enough of the axis, the upper bound would fall below the lower bound.

## The two bounds on the same list

[Equation (153), p. 119](ordinary-rh.pdf#page=119) is a useful starting point. Fix the shifts of the intervals. A price assigns a cost to a table subject to the allowed local operations. The proof specifies a finite list of coefficient tables before choosing prices. For each table $U$, write $Y_U-Y_\ast$ for its excess over a common reference cost. The output has $n$ coordinates.

- For **every** choice of prices satisfying the tests, digit recovery gives **some** table with $Y_U-Y_\ast\gt13n$. The table may depend on the prices.
- If the exceptional intervals had too much total logarithmic length, divisibility would give **one** choice of prices for which **every** table on that list satisfies $Y_U-Y_\ast\lt4n$.

Apply the first assertion to the prices in the second. The same table would satisfy both inequalities. Fixing the list in advance is what lets the proof request all the upper bounds at once. [Appendix B](ordinary-rh.pdf#page=164) uses separate margins to certify the result of an additional search.

## The prime sum and its scale

[Sections 1.1–1.2, pp. 5–8](ordinary-rh.pdf#page=5). Fix a scale $X$. At dilation $s$, a prime $p$ contributes $(p-1)\log p/p^2$ if $sp/X$ belongs to $(1,2]$. For Theorem 2, partition this interval into cells and multiply each cell by a separately chosen integer power of two. Taking all the exponents to be zero recovers the original interval.

The dilations range from $1/b$ to $b$. The integer $m$ counts how many times each selected prime contributes to the main saving. Since $X=m^2b^{100}$,

```math
\frac{1}{m}=\frac{b^{50}}{\sqrt X}.
```

The error is $32\log(m)/m$. To bring its exponent in $X$ close to $-1/2$, take $b$ to be a small power of $X$. Equation (1) sets $b=2^t$ and $m=b^J$, so $b=X^{1/(2J+100)}$.

Two constants have different roles. The number $C=Xb^4$ makes the cells so short that at fixed $s$ each cell index can meet at most one prime across all allowed shifts. The constant $C_0$ bounds the logarithmic length of the exceptional set by $C_0\log 2$.

## Geometric calculations used in the estimates

### Selecting a nearby grid point

[Section 5.6, pp. 37–38](ordinary-rh.pdf#page=37) and [Section 13.2, pp. 112–113](ordinary-rh.pdf#page=112) both select a grid point by comparing lines. At a fixed $s$,

```math
2x_i s-x_i^2=s^2-(s-x_i)^2.
```

The largest value on the left selects the nearest $x_i$. Section 5.6 uses tangents to $u^2/2$ to reproduce its grid values by a piecewise linear function with increasing slopes. Section 13.2 assigns a line to each sample on a long row. The highest line selects the nearest sample. A short row uses one list of primes throughout its interval.

### Copying an index to a third site

[Sections 6.2–6.3, pp. 41–44](ordinary-rh.pdf#page=41). Two sites $a,b$ can each compute the integer $h$ from their own indices. We want to record $h$ at $c$, where a local map cannot inspect either of those indices.

Append independent indices $u,v,g$ at $a,b,c$ respectively, with the same range as $h$. First retain terms with $g=h+u-v$. On these terms,

```math
(-h^2-2hu)+2hv+g^2=(g-h)^2.
```

The three summands on the left can be computed separately at $a,b,c$. Retaining a total of zero gives $g=h$ at $c$ and leaves an independent common index $u=v$ at $a,b$. Both tests compare integers even when the table entries are taken modulo two.

The shared index left at $a,b$ accounts for the price of the old edge. Subtracting it leaves an upper bound on the copying cost equal to the increase in half-perimeter times the logarithm of the alphabet size, up to any requested tolerance. Pages 41–42 use formal polynomials to bound the cost of the two tests on many copies.

In [Figure 9, p. 44](ordinary-rh.pdf#page=44), a direct estimate using $O,D$ costs more than five bits. Copying to $A$ first increases the half-perimeter by one. The next step can subtract the length of the whole edge $AD$ and costs at most four more bits. Erasing the copy at $A$ leaves the convex hull unchanged.

### From one direction to several

[Section 9.3, pp. 61–64](ordinary-rh.pdf#page=61). For two sites a unit distance apart, a shared index is called a wire. At a charge $d\gt0$ per degree, the price of the powers is $-\log(1-e^{-d})$. We want a measure on the plane that reproduces this price in every direction. If its projection on an axis has density $g$, the required integral is

```math
\int_d^\infty (s-d)g(s)\,ds.
```

Two derivatives with respect to $d$ recover $g(d)$. A uniform point on a sphere of radius $r$ in three dimensions projects uniformly onto $[-r,r]$ along any unit axis. A single choice of weights for these spheres can therefore supply the desired density along every axis of the plane.

[Equation (53), p. 63](ordinary-rh.pdf#page=63) extends the calculation to maxima of several affine functions. Let $u$ be the first two coordinates of a uniform point on the unit sphere. For a point $P$ with $R=|P|\gt0$, the projection $u\cdot P$ is uniform on $[-R,R]$. For $j\ge0$ the mean of $(u\cdot P-j)_+$ is $(R-j)_+^2/(4R)$, where the positive part of $x$ is $\max(x,0)$.

Take these means for $j=0,d,2d$ with coefficients $-3,4,-1$ and add $d$. For $R\ge2d$ the result vanishes because

```math
3R^2-4(R-d)^2+(R-2d)^2=4dR.
```

Inside the disk the weight is nonnegative. Translate it to the grid points and weight each translate by the function value there. Finally discard terms with a breakpoint too close to the origin and subtract the affine part near the origin. The remaining positive parts have the form required by the one-direction calculation.

## Recovering the digits of an integer

### Recovering a field element while retaining the row index

[Lemma 48, p. 68](ordinary-rh.pdf#page=68) and [the output bits, p. 118](ordinary-rh.pdf#page=118). Let $q$ be prime and $z$ an element of the field with $q$ elements. The power columns use $X=z-\sum_iY_i$, with one independent formal variable $Y_i$ for each row. We need to record $z$ at a specified site and keep the row index. Direct addition would require access to $X$ and all the $Y_i$ at once.

Instead, $X^q-X=\sum_i(Y_i-Y_i^q)$ can be computed from either side. Lemma 48 checks which description is available in each direction. The difference alone cannot distinguish the values of $z$. Add its successive Frobenius powers back to $X$. The intermediate terms cancel, giving

```math
X+\sum_{j=0}^{k-1}(X^q-X)^{q^j}=X^{q^k}=z-\sum_iY_i^{q^k}.
```

Fix the row degrees to be extracted and take $q^k$ larger than each of them. The terms containing $Y_i^{q^k}$ cannot contribute to those coefficients. Section 14 uses one variable and $q=2$ to copy a bit to $D/16$ while retaining the degree index.

[Theorem 49, p. 70](ordinary-rh.pdf#page=70) places a copy at $V=(0,1)$. The available depth depends on both coordinates of a point $P=(s,r)$. It measures how much of the cost in that direction the existing data can already supply. For a positive height $r$ in the range used in the proof, take the first $j\ge0$ with $q^jr\ge C$. This places $q^jP$ in the strip from height $C$ to $qC$. Taking the $q^j$-th power preserves the field element and multiplies the available depth by $q^j$. The measure of the piece decreases by the reciprocal factor. The hypothesis on disjoint interiors prevents double counting. The proof bounds the omitted part near height zero separately. The power site and both row sites in the last step lie on the line through the origin and $V$.

### The corrected sum and its bits

[Section 10.1, pp. 71–74](ordinary-rh.pdf#page=71) and [Section 10.7, pp. 94–95](ordinary-rh.pdf#page=94). Work in one output coordinate. Split the contribution $z_j$ at position $j$ into two integers $U_j^-,U_j^+$ whose sum is $z_j$ modulo $2^N$. Sum the first shares and the second shares separately. Write $S,S'$ for the least nonnegative residues of those sums modulo $2^N$, and $Z_\Sigma$ for the integer sum of the $z_j$. The output is

```math
y=S\bmod 2^w=(Z_\Sigma-S')\bmod 2^w.
```

Since $w\lt N$, reducing modulo $2^N$ preserves the low $w$ bits. In [Example 51](ordinary-rh.pdf#page=73), $Z_\Sigma=-9$ in both computations. Changing just one split changes $S'$ and gives outputs 7 and 5.

In a running sum of the first shares, a later term could still change a low bit. To make bit $j$ permanent, write $z_j=2^jo_j+E_j$ and set $C_j=E_j-(U_j^+\bmod 2^j)$. Subtracting this correction gives a multiple of $2^j$.

```math
z_j-U_j^+-C_j=2^j\left(o_j-\left\lfloor U_j^+/2^j\right\rfloor\right).
```

Let $A_j$ be the sum of the corrected terms at positions $m$ through $j-1$. Every term after position $j$ is divisible by $2^{j+1}$, so bit $j$ of $A_{j+1}$ is already bit $j$ of $A_N$. The origin can compute the carry from $A_j$. The cost of copying the carry to the required site enters [equation (110), p. 93](ordinary-rh.pdf#page=93).

In [Figure 14](ordinary-rh.pdf#page=73) both partial sums are 14 before position 3. The next terms are 8 and 16, and both terms at position 4 are zero. The results 22 and 30 have bit 3 equal to 0 and 1 respectively, counting from bit 0. For a second check, the left panel gives $S'=0$ and $Z_\Sigma-S'=-9=8(-2)+7$. Subtract $C_\Sigma=\sum_j C_j=-63$ to obtain $54\equiv22\bmod32$.

In general $2^m$ divides $A_N$, so $y$ and $C_\Sigma$ have the same low $m$ bits. Once $D$ has the quotient $K_y$ and can recover $C_\Sigma$, only the remaining $a=w-m$ bits of $y$ are needed to reconstruct $A_N$ modulo $2^N$.

For each output coordinate, the $N-m$ updates contribute close to $c/2$ each, with $c=\log 2$. Accounting for the high $N-w$ bits leaves $w-m=a$ increments. Supplying each of the extra $a$ bits of the remainder costs at most $15c/32$. Before the signed part of the quotient and the other errors, this leaves

```math
a\left(\frac c2-\frac{15c}{32}\right)=\frac{ac}{32}.
```

[Equations (115)–(116), p. 95](ordinary-rh.pdf#page=95) account for the remaining costs. The choice $a=2^{138}$ suffices for those bounds.

### Computing a sum on two opposite rays

[Proposition 54, p. 74](ordinary-rh.pdf#page=74). In [equation (98), p. 86](ordinary-rh.pdf#page=86), two sums represent the same residue. The following calculation explains why the site between them can record the residue at arbitrarily small additional cost.

Take $v=(1,0)$. Store 5 and 6 at $(1,1),(1,2)$ above it and 1 and 2 at $(1,-1),(1,-2)$ below it. Both sums are $z=3$ modulo 8. The example shows one assignment. The price comparison uses a single operation on all assignments with equal sums.

Introduce a new independent index $w$ at $v$ ranging over the eight residues. For $w=7$ the two additions going up give $7+5\equiv4$ and $4+6\equiv2$. Going down gives 0 and then 2. Both endpoints record $w+z$. Since $v$ lies on their segment, it can copy that value at arbitrarily small cost and subtract $w$ to get 3.

The additions transmit one residue along four unit segments at a total cost of $4\log 8$. For fixed old data, as $w$ runs through the eight values, so does $w+z$. After erasing the intermediate records and $w$, the endpoints still share an independent index. Their distance is four, so that index alone has price $4\log 8$. Subtracting its price accounts for the entire cost of the transmissions.

### Separating one summand

The sites $D_-,D_+$ hold $U_j^-,U_j^+$ respectively. Their sum modulo $2^j$ is already represented at the midpoint $D$ by $E_j$. On the left ray use $U_j^-$. On the right ray use $E_j-U_j^+$. These values agree modulo $2^j$, and both closed rays contain $D$. Proposition 54 supplies the first share modulo $2^j$ at $D$. Subtracting it from the sum supplies the other share. Section 10.6 uses the same subtraction at $D=(A+C)/2$.

On [page 86](ordinary-rh.pdf#page=86), a single sum encodes a list of labels. Each split puts the current label on one triangle base. All later labels remain on the other base, where they can be added. The line through $P_+$ perpendicular to both bases allows the same subtraction. Use the remaining sum as the total for the next step. The labels are recovered in the order of the splits.

### The size of a split

[Sections 10.3–10.4, pp. 78–84](ordinary-rh.pdf#page=78). The slope interval on each side has length $B^{121}$ and cell width $B^{-250}$. This gives $B^{371}$ cells on each side and $B^{742}$ left-right pairs. The two partitions together give $2B^{742}$ pairs per coordinate.

[Example 59](ordinary-rh.pdf#page=80) uses the permutation that interchanges two coordinates. For two choices of inputs the integer differences are $(-1,0)$ and $(1,0)$. Both become $(1,0)$ modulo two. Keeping the signs over the integers lets us account for the two contributions separately.

The two rows of [equation (86), p. 82](ordinary-rh.pdf#page=82) use the same construction with different degrees. The size bound $T_R$ for the last cuts, relative to their scale $\Lambda$, satisfies $T_R/\Lambda=C_\ast^r/\Gamma^{K-m}$. The earlier positions allow $K=m$. The later ones use $K=2m-1$, which gives the additional divisor $\Gamma^{m-1}$. The other parameters also have to meet the divisibility and size conditions following (86).

### Cancelling the correction at a common site

[Section 10.5, pp. 84–88](ordinary-rh.pdf#page=84). The required residue at $D$ is $e=u_\beta-u_\alpha\bmod 2\Lambda$. We can subtract two readings if both include the same correction $Y_r$. Combining [equation (97)](ordinary-rh.pdf#page=85) with the two cuts gives

```math
u_\beta+Y_r=v_\beta+B_r,\qquad u_\alpha+Y_r=v_\alpha+B_r.
```

For an intermediate row $i$, [equation (98)](ordinary-rh.pdf#page=86) gives $p_i+Y_i\equiv q_i+B_i\pmod{2\Lambda}$. In this calculation $N$ denotes the site $N_{i-1}$. At $N$ the first shares from earlier rows determine $Y_i$. At $R$ the recovered residues determine $B_i$. The terms $p_i,q_i$ are available on the two triangle bases.

The identity $(N-R)\cdot P'=g_0(\lambda s-\theta_i\ell)$ puts the line through $N,R$ perpendicular to the bases. On extending the line to the two bases, the records occur in the order

```math
p_i,\quad Y_i,\quad B_i,\quad q_i.
```

At each point of $[N,R]$, the left ray supplies $p_i+Y_i$ and the right ray supplies $B_i+q_i$. The sums agree modulo $2\Lambda$. Proposition 54 gives their common value on the segment. At $R$, subtract the known $B_i$ to recover $q_i\bmod 2\Lambda$ for the next row.

Apply this argument twice on the last row, once for each cut. Each resulting segment and the origin span a triangle. In the right panel of [Figure 17](ordinary-rh.pdf#page=87) both triangles contain $D$, so we can subtract the two readings there.

[Example 61, p. 88](ordinary-rh.pdf#page=88) illustrates the integer arithmetic. At $j=2$ the modulus is 8. Both cuts use $Y_2=-7$ and $B_2=4$.

| Cut | From the side of $N$ | From the side of $R$ | Residue modulo 8 |
| --- | --- | --- | --- |
| $\beta$ | $13-7$ | $2+4$ | $6$ |
| $\alpha$ | $4-7$ | $-7+4$ | $5$ |

At $D$ subtraction gives $6-5=1$, which is $(13-4)\bmod 8$. The two occurrences of $-7$ cancel.

### The cost of one update

[Section 10.6, pp. 89–94](ordinary-rh.pdf#page=89). Each row records a binary word $Y$ and a permutation $\pi$ at the origin $O$. We want to append $b_\pi=\pi Y$ at $V$ by the same local maps for all rows. The word $Y$ is already at $O$ and $Q_\ast$, so it can be copied to $V$ on that segment for free. The permutation is available only on or below the horizontal axis. For the chosen word length, [Proposition 38](ordinary-rh.pdf#page=53) bounds the cost of appending $b_\pi$ from below by nearly $\log 2$ per coordinate.

The comparison on [page 93](ordinary-rh.pdf#page=93) prices the same table $T_{j\ast}^V$ with that extra copy in two ways. Put $c=\log 2$. The current table and residues have reference cost $\Pi_j$. The excess cost of update $j$ is $\Delta_j$ and the word has length $n$. The signs $\preceq$ allow an arbitrarily small tolerance specified in advance.

```math
c-\frac{3c}{T_0}
\preceq\frac{\mathsf J(T_{j\ast}^V)-\Pi_j}{n}
\preceq c+\lambda(\Delta_j/n+cv_\star)-\int(S-I)\,d\Lambda .
```

The lower bound in [equation (109)](ordinary-rh.pdf#page=92) prices copying before splitting. For the upper bound, first obtain the bit from the update, then complete the copy. Here $I$ measures the input cost and $S$ the saving on the output. Subtracting $c$ shows why a lower bound on the integral of the net saving forces a lower bound on $\Delta_j$.

1. [Equations (101)–(102), p. 89](ordinary-rh.pdf#page=89) test whether the two inputs to a product are close. The grid spacing is $\chi$ and the slope increases by $\eta\chi$ at each breakpoint. If the horizontal coordinates differ by at least $3\chi$, a single breakpoint near their midpoint contributes at least $\eta\chi^2=B^{-26}$ in the specified range.

2. [Equations (103)–(104), p. 90](ordinary-rh.pdf#page=90) restrict the error estimate to the directions where we need a gain in depth. Write $P=(s,r)$, $t=s/2$ and $f=o_j\bmod 2$. The desired starting depth is $\gamma\Phi$. Equation (103) defines $\Phi$ by taking the positive part of the minimum of four bounds. The last is the projection $s+H_\ast r$ of the second share at $D_+$. Thus $\Phi\gt0$ implies $s\gt0$ and $r/s\gt-1/H_\ast\gt-g$. All left sectors of the first split have slopes less than $-g$. In the directions under consideration their support bounds allow the sum $u$ on the right to replace $b_\pi$ to the required depth.

   [Equation (107), p. 91](ordinary-rh.pdf#page=91) separates the error into two products and a square. Write $X=\pi L^+$ and $U=\pi R^+$. The left and right sums $L^+,R^+$ come from the second split and $L^-,R^-$ from the first. All four involve formal variables.

   ```math
   XU-L^-R^- - b_\pi=(X-U-L^-)U+L^-(U-R^-)+(U-b_\pi)^2 .
   ```

   Each of the first two products contains a difference between two computations. For the square, control $U-b_\pi$ at $P/2$ and double the depth at $P$. In characteristic two the identity needs $b_\pi^2=b_\pi$ for the actual bit. It does not require $U^2=U$ for a formal polynomial.

   Combining these estimates with the bound for the selected products gives depth at least $v_\star\Phi$ for $f-b_\pi$, where $v_\star=\gamma(1+\sigma)$. The depth of $b_\pi$ itself is at least $2X_0(t)\ge\gamma\Phi$. Therefore $f=b_\pi+(f-b_\pi)$ already has depth $\gamma\Phi$. Once we raise its depth to $v_\star\Phi$, subtraction gives that same bound for $b_\pi$.

3. [Equation (110), p. 93](ordinary-rh.pdf#page=93) computes the cost. The two endpoints of the interpolation provide depth coefficients $\gamma$ and $1$. To increase the coefficient by just $\gamma\sigma$, we need a fraction $\lambda=\gamma\sigma/(1-\gamma)$ of the extra cost $\Delta_j+ncv_\star$. This includes the cost of transmitting the carry.

4. [Figure 20, p. 94](ordinary-rh.pdf#page=94) pairs the input direction $(s,-r)$ with the output direction $(2s,2r)$. Doubling the radius halves the measure, and squaring the bit doubles the depth bound. These factors cancel, leaving the gain $\sigma X_0$ on the interior region. The lower bound on the net saving contains a factor $\gamma\sigma$. Dividing by $\lambda$ turns that factor into $1-\gamma$. [Equation (111)](ordinary-rh.pdf#page=94) then gives a lower bound close to $c/2$ per coordinate. The error is divided by the same $\lambda$, which explains why $\gamma/\sigma$ must be small.

In the right panel of Figure 20 the slope $u=r/s$ gives the ordinate $y=u/(2\sqrt{1+u^2})$. Nonnegative slopes occupy $0\le y\lt1/2$ and $x=\log s$ runs from 0 to $c$. In these coordinates $s\,d\Lambda=dx\,dy$, so the full rectangle has area $c/2$. Inside the dashed rectangle the saving per unit area is at least $\gamma\sigma(1-6\eta)$. The two hatched strips where a loss is possible have total height $2\gamma$ and width less than one. At most $\gamma$ is lost per unit area, for a total loss of at most $2\gamma^2$.

[Equation (114), p. 95](ordinary-rh.pdf#page=95) uses the half-perimeter again. A bit at $O,D_-,xD$ is needed at $D$. The half-perimeter increases by at most $(1-x)/2$. Setting $x=0$ and $x=1/16$ gives the two bounds $c/2$ and $15c/32$ used to account for the high bits and the correction.

## From divisibility to the prime sum

### Multiplicity of a prime in the coefficient calculation

[Section 11.1, pp. 96–98](ordinary-rh.pdf#page=96) and [Section 12, pp. 102–105](ordinary-rh.pdf#page=102). Impose $A^p=a$ and $B^p=b$. If $x^p\equiv a+b\pmod p$, the remainder of $(x-A-B)^p$ modulo those two relations has every coefficient divisible by $p$. Indeed, in characteristic $p$ the power reduces to $x^p-a-b$. For exponent $d=pk+r$ with $0\le r\lt p$, this gives $k$ factors of $p$. Lemma 65 applies the bound to the constant coefficient.

[Equation (119), p. 97](ordinary-rh.pdf#page=97) realizes the two changes separately at the sites that hold the relevant indices. Both changes have integer inverses. In [Example 66](ordinary-rh.pdf#page=98) the sequence $8\to4\to6\to4\to8$ tracks the coefficient of $Y$ through the forward and inverse steps.

Section 12 checks how much multiplicity survives in the actual rows. [Equation (122)](ordinary-rh.pdf#page=103) gives two bounds because the horizontal ranges grow at different rates. For the bound with multiplicity, one increment $\xi$ can be replaced by $\xi'$. This makes the range at row $m$ reach $\sigma_{m-1}+\xi'=1+\rho$.

### Keeping the list of primes valid when the sample moves

[Section 13.2, pp. 109–114](ordinary-rh.pdf#page=109). Three intervals have the same centre $S$. Within radius $\ell$ the list of primes stays fixed. Within radius $\ell/12$ the estimate reaches the required lower bound. Counting only within radius $\ell/16$ leaves a margin of $\ell/48$. [Page 112](ordinary-rh.pdf#page=112) bounds the displacement from $px$ to $ps$ when the sample moves from $x$ to $s$.

[Example 72](ordinary-rh.pdf#page=111) uses two membership tests. First fix a prime and follow the image of the whole interval. Then fix the sample and list the primes whose products with that sample lie in the required sets. Membership in $L$ contributes with multiplicity $m$. Each membership in a set $K_S$ contributes with multiplicity one. [Equation (139)](ordinary-rh.pdf#page=112) bounds the total weighted contribution.

### The degree index that remains after recovery

[Equation (141), p. 114](ordinary-rh.pdf#page=114) and [equation (150), pp. 117–118](ordinary-rh.pdf#page=117). Fix an auxiliary integer $x$. The table has two indices, the power $u$ and the row degree $e$. The origin already holds $x$. If two wires share $u,e$ with the origin, a local map can form $\binom{u}{e}x^{u-e}$ for $u\ge e$ and zero otherwise. This bounds the cost of producing the entire coefficient table.

After reduction modulo two, we want to recover a bit $z$ at the power site and retain the degree shared with the row site. For $X=z+Y$ we have $X+X^2=Y+Y^2$ because $z^2=z$. Hence

```math
[Y^n]\,X^b(X+X^2)^n=[Y^n]\,(z+Y)^bY^n(1+Y)^n=z^b.
```

Taking $b=0,1$ gives $(1,z)$ and preserves the common index $n$.

On some rows the cost of using $X^2$ exceeds the allowance. [Example 75](ordinary-rh.pdf#page=118) pairs $X_1^2$ with $X_2$ for the same bit. The sum $X_1^2+X_2$ still eliminates $z$. The weight of $Y_1^2$ is 6, below the weight 8 of $Y_2$, so the term of least weight supplies the square needed for the first row.

In (141) the price of the surviving wire is subtracted from the combined price of the original two wires. The leading term in the upper bound is proportional to $\log(R/l)$ for an interval $[l,R]$. Summing these logarithmic lengths for the same auxiliary integer gives $\log Q_i$, where $Q_i$ is the size of its residue alphabet. Section 14 combines this cost calculation with the two bounds on the finite list.

## The counting argument in Section 15

### What a replacement has to preserve

[Pages 120–122](ordinary-rh.pdf#page=120). The four words at the corners are $a,b,c,d$ in order. We want to count rows with $a=c$ and $b=d$. Cut the two crossing wires of a network. For a fixed external assignment $x$ and endpoint tuple $t=(a,b,c,d)$, let $P(x,t)$ be the signed count of completions in the remaining network. Inserting a table $V$ gives $(PV)(x)=\sum_t P(x,t)V(t)$.

Use one integer linear form $\varphi$ on the outer boundary throughout the replacement tree. At each cut compute $g_t=\sum_x\varphi_xP(x,t)$ anew. The identity $\varphi(PV)=g(V)$ lets the proof pass vanishing at all the children back to the parent, provided the coefficient bound on $g$ holds. Only then does the proof apply integer division once to the entire boundary table.

[Example 77](ordinary-rh.pdf#page=121) moves a column of counts from tuple $0101$ to $0111$. The two selected side counts stay fixed, but the crossing counts change from $(8,8)$ to $(4,5)$.

### Bounding the number of ports left after merging

[Pages 126–128](ordinary-rh.pdf#page=126). Replacing a part with $d$ external ports can require $3d$ vertices. The proof therefore bounds how many ports still lead to other parts after a round.

Process parts in decreasing order of load, breaking ties by name. For each part, order its neighbouring centres by name and inspect only the first 32. Join the first centre that passes the load test. If none passes, make the current part a centre. This determines a unique history.

A 33rd neighbour could pass the test. To see why the estimate survives, let $d_i$ count the ports of part $i$, each of weight $Q$. Its load $l_i$ includes the vertices as well, so $Qd_i\le l_i$. If there are $b_i\gt32$ earlier neighbouring centres and $m_{ij}$ counts the edges to centre $j$, then

```math
32Q\sum_j m_{ij}\le32Qd_i\le32l_i\le b_i l_i.
```

If $b_i\le32$ and the part becomes a centre, all its neighbouring centres failed the test. Summing $32Qm_{ij}\le l_i$ over them gives the same bound.

### Grouping terms by denominator

[Pages 129–133](ordinary-rh.pdf#page=129). In [Example 83 and Figure 30](ordinary-rh.pdf#page=129), combine the two terms without denominators first. They give $8-2=6$. Large positive powers of two can cancel.

For a term $2^eV$, put $t=\max(-e,0)$. Let $X_{P,t}$ be the sum in group $t$ of part $P$, and $X_P$ the original value of the whole part. Then

```math
X_{P,0}=X_P-\sum_{t\gt0}X_{P,t}.
```

This bounds the entire group with no denominator using the original value and the negative powers. First bound the truncation error for groups with large denominators. Then expand the retained groups and discard products of positive total exponent, each of which is an even integer. [Equation (159)](ordinary-rh.pdf#page=132) combines these steps.

Here $a$ is the factor by which the volume must decrease. The old volume bound is $V$ and each of four classes of new records may use at most $V/(4a)$. A new disk with waiting time $K$ uses at most $12KQ_0^K=B/(4a)$. Each such disk contributes at least $2BF$ to a sum of absolute exponents bounded by $2FV$. Thus there are at most $V/B$ such disks, within the allowance for their class.

### Counting an admissible record once

[Pages 137–141](ordinary-rh.pdf#page=137). Just below [equation (164)](ordinary-rh.pdf#page=138), the exterior reports, the rows checking the ranks and the interior records of all groups form one table. Sort the rows by their full names, retaining repetitions. Give each address $L_\ast$ consecutive rows and use a single kind of blank row. This avoids counting permutations of the same records. A separate fixed slot at each address carries the address $p$, the input bit $x_p$ and the exponent $i$ being tested.

For a proposed record $z$, a candidate list $w$ supplies the full inputs to each logic gate. Each local test can inspect only two columns. Pairwise consistency alone need not guarantee a valid row. Here one column holds all the inputs of a gate. A bit taken from $z$ can be checked against $z$. A bit taken from an earlier gate can be checked against that gate's input column, which determines its output. In gate order this forces each column uniquely. Summing over $w$ therefore gives the indicator of a valid record.

For a fixed local rule $f$, the set of allowed addresses $\mathcal A_f$ must work for every input $x$. The [last step, p. 141](ordinary-rh.pdf#page=141) takes $x=\mathbf1_{\mathcal A_f}$. The two descriptions now select exactly the same addresses, yet the two counts differ by one. Their distance modulo two cannot be at most $1/4$.

## The height comparison in Section 16

[Page 141](ordinary-rh.pdf#page=141). Fix an integer array $W$ and a linear form $f$ with integer coefficients. The expansions of $W$ can be different at every prime. They all give the same integer $z=f(W)$. If $z$ is nonzero and $\mathcal P$ is a finite set of primes, then

```math
\log_2 |z|+\sum_{p\in\mathcal P}\log_2|z|_p\ge0.
```

Here $|z|_p=p^{-v_p(z)}$. The inequality says that the product of the selected prime powers dividing $z$ is at most $|z|$.

In [Section 16.2, pp. 146–148](ordinary-rh.pdf#page=146), the indices $i,j$ have the same range but different roles. At fixed $j$ the average over $i$ reduces the error in the distance bound. The proof then selects one $j$ that works for every segment. Choosing $j$ separately for each segment would lose the common placement.

In [equation (170), p. 148](ordinary-rh.pdf#page=148), each fixed product has a size allowance at every place, including the ordinary absolute value. Subtract the average allowance across places. The differences sum to zero. The term left over enters the logarithmic size bound with a plus sign and the cost bound with a minus sign.

[Page 151](ordinary-rh.pdf#page=151) writes this term for one block as $j+\bar B$, with $j$ the exponent and $\bar B$ the average offset. The parameters here are local to Section 16. Set $\chi=c+4ar+1$. The integer test on a product of length $\ell$ allows coefficients of size at most $2^{c\ell}$. The connecting bits and output contribute another $4ar\ell$ to the logarithmic bound. For a block of length $l$ set $g=j+\lceil\bar B+1+\chi l\rceil$. Then

```math
1\le g-(j+\bar B+\chi l)\lt2.
```

The two ends of this rounding estimate serve different purposes.

- The test retains precisely the products with $\sum g\gt0$. On a discarded product of total length $\ell$, the unit of slack per block gives $\sum(j+\bar B)\lt-\chi\ell$. If $f$ vanishes on every retained product, only discarded products contribute to $z$. Summing the logarithmic upper bounds over the places gives a strictly negative result, impossible for a nonzero integer. Thus $z=0$.
- To construct a retained product, split it into shorter products. A factor may have $\sum g=0$. For every factor of total length $l$ with $\sum g\ge0$, the other end of the rounding estimate bounds the extra cost by $\lambda(\chi+2)l$. This allows a choice of column within the cost bound. [Example 90](ordinary-rh.pdf#page=150) checks why the endpoints still coincide after changing columns.

## From prime sums to zeros

[Section 17.1, p. 153](ordinary-rh.pdf#page=153). For each weight first choose a vector of shifts valid at every dilation. The exceptional sets for different weights need not coincide. Bounding the length of their union leaves a rational dilation $s$ that works for the entire block of weights.

The need for a common $s$ becomes visible in [equation (182), p. 160](ordinary-rh.pdf#page=160). Fix $u=\log s$. If the radius of convergence is smaller than the distance to the real pole, take the rightmost conjugate pair on the nearest circle of poles. Its leading contribution at degree $k+j$ is $2\operatorname{Re}(A\xi^j)$. Here $A$ depends on $k,u$, and $\xi=1/a$ depends only on the pole $a$ in the upper half-plane.

Increasing the degree by one decreases the phase by $\arg a$. In a sufficiently long block some phase lies within $\arg a/2$ of the positive real axis. Changing $s$ with the degree could change both the initial phase and the amplitude. Keeping $s$ fixed lets the proof compare the resulting positive term with the arithmetic upper bound. [Page 161](ordinary-rh.pdf#page=161) obtains a lower bound for the radius of convergence and then bounds the real parts of the zeros.

## Free copying in Appendix C

[Figure 36, p. 166](ordinary-rh.pdf#page=166). Work modulo 8 with destination $v=(1,0)$. Put $a$ at $A_1=(1,1)$ and $b$ at $A_2=(2,-1)$. Record their sum $u=a+b$ at both $R=(1,-1)$ and $S=(0,1)$. The requested output $z$ is 1 if $u=0$ and 0 otherwise. The hull of the origin and the two copies of $u$ reaches the horizontal axis only as far as $(1/2,0)$. How do the separate records of $a,b$ help?

For a normal vector $(1,t)$, use sites $(x,y)$ satisfying $x+ty\ge1$. Substitution of the four coordinates gives three ways to obtain $u$. The last two columns split the expression according to the sign of the site's second coordinate.

| Range | Expression for $u$ | Subtotal for $y\gt0$ | Subtotal for $y\lt0$ |
| --- | --- | --- | --- |
| $t\le0$ | $u$ at $R$ | 0 | $u$ |
| $0\le t\le1$ | $a+b$ | $a$ | $b$ |
| $1\le t$ | $u$ at $S$ | $u$ | 0 |

At $t=0$, the change in the upper subtotal is $a=u-b$. On the vertical line through $v$, the upper ray has $a$ at $A_1$. The lower ray has $u$ at $R$ and can use $b$ at $A_2/2$, on the segment from the origin to $A_2$. At $t=1$ the change is $b=u-a$. On the line through $S,A_2$, one ray has $b$ at $A_2$ and the other has $u$ at $S$ and $a$ at $A_1/2$. Proposition 54 gives both summands at $v$. For $a=5,b=6$ this gives $u=3$ and $z=0$. The two identities hold for all pairs $a,b$.

[Section C.1, pp. 166–168](ordinary-rh.pdf#page=166) gives the general criterion. Suppose the row indices form a finite abelian group, the origin records the index, and each original site records a homomorphism of that group. For each pair of rows with different requested outputs, take the convex hull of the origin and the sites where their records differ. The output can be copied at arbitrarily small cost, even when additional records must be retained, exactly when the destination belongs to every such hull. The proof passes to a quotient by the periods of the requested function and obtains additive expressions to which Proposition 54 applies.

[Sections C.2–C.3, pp. 168–170](ordinary-rh.pdf#page=168) explain a limitation of bipartite comparisons in Section 8. Two tables can have different copying costs even when every bipartition gives matching matrices, provided each bipartition can use its own row and column permutations. In the cheaper construction the two endpoints compute a representative permutation $\sigma(\pi)$ from the original index $\pi$. The destination already has the word. Sending the representative suffices to reorder it, so the number of distinct representatives bounds the cost of that step.
