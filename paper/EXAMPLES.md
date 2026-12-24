# Worked examples

The [paper](ordinary-rh.pdf) numbers its 40 examples in the same sequence as the theorems and lemmas. A grey line in the margin marks each example. The example numbers below link to the PDF, and the titles link to the TeX source.

[Prime sums and tensor notation](ordinary-rh.pdf#page=3) · [Polynomials, integers and zeros](ordinary-rh.pdf#page=4) · [Proof outline](ordinary-rh.pdf#page=6) · [Theorem dependencies](ordinary-rh.pdf#page=162) · [Reading guide](READING.md)

Section 2.2 gives the digit formula for every nonnegative integer before applying it to three candidates in Example 6. The small parameters in Example 61 check how two contributions give one remainder. Example 66 checks both changes of indices and their inverses.

## Prime sums, powers and local computations

| Example | Section | Pages | Calculation | What to check |
| ---: | ---: | ---: | --- | --- |
| [3](ordinary-rh.pdf#page=8) | 1.2 | 8 | [Right endpoints of adjacent cells](source/opening.tex#L116) | At $s=18/17$ the prime 17 still counts. The prime 7 enters only after $s=9/7$. The threshold $\log(8/5)$ is specific to this example. |
| [5](ordinary-rh.pdf#page=9) | 1.2 | 9 | [The size of the output](source/opening.tex#L208) | For $\epsilon=1/4$ and $N=1$, the exponent in the output $X=2^k$ already takes 172 bits to write in binary. |
| [6](ordinary-rh.pdf#page=11) | 2.2 | 11–12 | [Binary recovery for three odd integers](source/guide.tex#L67) | Set $r=(y-1)/2$. The parities of $r$ and $(r-r^2)/2$ distinguish $5,7,11$. Apply the rational change of columns before reducing modulo 2. |
| [7](ordinary-rh.pdf#page=13) | 3.2 | 13 | [Indices for the three odd integers](source/local.tex#L74) | Reducing the entries modulo 2 leaves one coordinate for each candidate integer. Merging the indices by residue would identify all three candidates. |
| [8](ordinary-rh.pdf#page=13) | 3.3 | 13–14 | [Grouping words by total valuation](source/local.tex#L117) | Group products of $1,2,24$ by their total exponent of 2. In the given units the limiting price per copy is $\log(13/8)$. |

## Tensor prices and geometry

| Example | Section | Pages | Calculation | What to check |
| ---: | ---: | ---: | --- | --- |
| [10](ordinary-rh.pdf#page=16) | 4.1 | 16 | [A test on one copy and on two copies](source/comparisons.tex#L112) | Track the bound on the coefficients of the integer test. One copy passes, but two copies admit a test that fails. |
| [20](ordinary-rh.pdf#page=28) | 5.2 | 28 | [Adjacent pairs of bits](source/four-gap.tex#L37) | The two tables agree on all four adjacent pairs. The crossing counts are 4 and 0. This rules out using the four marginal counts alone. |
| [22](ordinary-rh.pdf#page=32) | 5.5 | 32 | [One sector of a wire](source/wiresums.tex#L59) | There are three ways to split degree 2 between two copies. Compute the price of the three-valued index, subtract the common penalty and divide by two. |
| [27](ordinary-rh.pdf#page=38) | 5.6 | 38 | [A test of the maximum norm](source/quadratic.tex#L43) | Apply the change of coordinates to the same grid points. The maximum norm would violate the price inequality. |
| [28](ordinary-rh.pdf#page=39) | 5.6 | 39 | [Counting the same pairs in two orders](source/quadratic.tex#L136) | Both orders count 36 pairs. The small grid illustrates the count. The error estimate uses the finer grid specified in the proof. |
| [29](ordinary-rh.pdf#page=44) | 6.3 | 44 | [Copying a bit through an intermediate site](source/labels.tex#L86) | In Figure 9, replace $OB$ by $OA,AB$ and then $AD$ by $AC,CD$. The two increments cost at most 1 and 4 bits. Removing the intermediate copy at $A$ leaves the convex hull unchanged. |
| [33](ordinary-rh.pdf#page=48) | 7.2 | 48 | [Two matrices with the same determinant and ranks](source/matrix-price.tex#L140) | Pair words by interchanging 2 and 3. One shared bit suffices for the forward conversion at every tensor power. The reverse conversion needs at least $(13/12)^n$ shared labels. |

## Copying and digit recovery

| Example | Section | Pages | Calculation | What to check |
| ---: | ---: | ---: | --- | --- |
| [36](ordinary-rh.pdf#page=52) | 8.1 | 52 | [The dependence on word length](source/permutations.tex#L16) | A fixed answer costs at most $1/600$ bit per position. For the full table one could send the permutation. Since $n!\le n^n$, a lower bound above $0.85$ bits per position requires $n\gt 2^{510}$. |
| [39](ordinary-rh.pdf#page=56) | 8.3 | 56 | [Matching positions in two blocks](source/mirror.tex#L242) | The four positions go to $2,4,1,3$ in that order. The matrices at the two ends stay fixed when the matching changes. |
| [40](ordinary-rh.pdf#page=58) | 9.2 | 58 | [Two copies with totals 1 and 3](source/k8sectors.tex#L12) | For complementary input bits, the row index $e$ and bit $z$ select column $2z+e$. Permuting the four columns recovers both values. |
| [42](ordinary-rh.pdf#page=60) | 9.2 | 60 | [Multiplication at a common position](source/k8sectors.tex#L154) | The displayed split attains the infimum. Use it to check how the two intercepts add. |
| [44](ordinary-rh.pdf#page=62) | 9.3 | 62 | [A change of slope on only part of a line](source/profiles.tex#L111) | Compare the slope jumps on two segments of the same vertical line. Their different sizes explain the need for approximation. |
| [45](ordinary-rh.pdf#page=65) | 9.4 | 65 | [Two decompositions of a sum](source/k8masks.tex#L26) | Adding the same function to both sides makes the lower bounds convex. At $x=1$ the two minima rise from 2 and 3 to 6 and 7. The difference stays 1. |
| [50](ordinary-rh.pdf#page=70) | 9.5 | 70 | [Two heights in one strip](source/k8probes.tex#L149) | Moving $(3,1)$ to $(6,2)$ doubles the saving from $1/2$ to 1 and halves the measure. |
| [51](ordinary-rh.pdf#page=73) | 10.1 | 73 | [Changing the split at position 3](source/k8layout.tex#L169) | Keep the sum $-9$ fixed and change the split at position 3. The corrected sums modulo 32 are 22 and 30. They differ only in bit 3. Check them against the quotients, outputs and corrections. |
| [56](ordinary-rh.pdf#page=77) | 10.2 | 77 | [Projections of two triangles](source/k8angles.tex#L146) | At the cut of slope $1/2$, both triangles have support 5 in direction $(2,1)$. Compare the directions in which both supports are positive after extension. |
| [58](ordinary-rh.pdf#page=78) | 10.3 | 78 | [Equal horizontal contributions](source/k8filter.tex#L30) | Use the slopes to find the fraction of the horizontal component supplied by each term. |
| [59](ordinary-rh.pdf#page=80) | 10.3 | 80 | [The signs of two products](source/k8filter.tex#L187) | Swapping the two coordinates gives integer differences $(-1,0)$ and $(1,0)$. Both reduce to $(1,0)$ modulo 2. |
| [60](ordinary-rh.pdf#page=81) | 10.3 | 81 | [Adding representatives before reduction](source/k8filter.tex#L294) | The integer sum gives $19-(5+1+6)=7$. Reducing the label total first changes 19 to 15 and the recovered term to 3. |
| [61](ordinary-rh.pdf#page=88) | 10.5 | 88–89 | [A remainder with two nonzero contributions](source/pair-examples.tex#L1) | Positions 2 and 6 contribute 7 and $-24$. Subtracting 1010 gives $-1027=8(-129)+5$. The small parameters test this identity. |
| [62](ordinary-rh.pdf#page=90) | 10.6 | 90 | [The gain at two neighbouring grid points](source/k8increment.tex#L64) | Compare the increments at two spacings on eight subintervals. The figure checks the piecewise linear formula. |

## Prime divisibility and the prime sum

| Example | Section | Pages | Calculation | What to check |
| ---: | ---: | ---: | --- | --- |
| [66](ordinary-rh.pdf#page=98) | 11.1 | 98 | [Two sites at the prime 3](source/coefficients.tex#L134) | At $p=3$ the coefficient of $Y$ follows $8\to4\to6\to4\to8$ through the changes and their inverses. At degree six the constant term in $A,B$ is $9(-28-4Y-2Y^2)$. |
| [72](ordinary-rh.pdf#page=111) | 13.2 | 111 | [Two membership tests for the same interval](source/k8sensors.tex#L166) | In the first test fix a prime and vary the dilation. In the second fix the sample and vary the prime. |
| [74](ordinary-rh.pdf#page=117) | 14.1 | 117 | [A sector with an odd entry](source/k8extraction.tex#L161) | With $p_2(5)=10$ and $p_2(7)=21$, all entries of the slice for $(5,5)$ are even. The slice for $(5,7)$ contains 441. Together with $(7,5)$ it gives the complementary inputs of Example 40. |
| [75](ordinary-rh.pdf#page=118) | 14.1 | 118 | [Two rows for one bit](source/k8extraction.tex#L259) | Split degree 3 into $2+1$. The column $X_1(X_1+X_1^2)(X_1^2+X_2)$ has input cost at most 12. Its lowest-weight term is $zY_1^3$, of weight 9. |

## The four-site obstruction and the height inequality

| Example | Section | Pages | Calculation | What to check |
| ---: | ---: | ---: | --- | --- |
| [76](ordinary-rh.pdf#page=121) | 15.1 | 121 | [The order of the two indices](source/gap-patch.tex#L71) | Reverse the two indices at one end of an edge before taking the signed sum. The result is zero. |
| [77](ordinary-rh.pdf#page=121) | 15.1 | 121 | [Two side tables at one crossing](source/gap-patch.tex#L102) | Change the endpoint tuple $0101$ to $0111$. The two side counts stay fixed while the crossing counts change from $(8,8)$ to $(4,5)$. |
| [79](ordinary-rh.pdf#page=125) | 15.1 | 125 | [Two possible decreases in chord weight](source/gap-patch.tex#L374) | The two alternative pairings reduce the total weight from 31 to 19 or 27. |
| [80](ordinary-rh.pdf#page=126) | 15.2 | 126 | [Joining two paths in opposite orders](source/gap-separator.tex#L79) | Count the faces before and after reversing the order of attachment. Compute the genus in each case. |
| [82](ordinary-rh.pdf#page=128) | 15.2 | 128 | [One round of merging](source/gap-separator.tex#L245) | Choose the centres in the prescribed order. After one round only $CD$ and $EF$ still join different parts. |
| [83](ordinary-rh.pdf#page=129) | 15.3 | 129 | [Denominators in a product](source/gap-compression.tex#L6) | Group the terms of $8X=23Y+64-1$ by denominator. In the product, removing $16,-4,-4$ leaves $33/4-8=1/4$. |
| [85](ordinary-rh.pdf#page=133) | 15.4 | 133 | [Neighbours of a four-bit address](source/gap-recut.tex#L17) | Find the two neighbours of $(0101,1)$ on the cycle. Flipping bit 1 of the address gives the third neighbour $(0111,1)$. |
| [89](ordinary-rh.pdf#page=142) | 16.1 | 142 | [An exponent in the tensor square](source/height-proof.tex#L103) | Three products have total degree zero. Track which additions each branch has already paid for. |
| [90](ordinary-rh.pdf#page=150) | 16.3 | 150 | [Aligning two rows at a common column](source/local-depth.tex#L79) | The two arrays give the same four positions at the join. Columns 1 and 2 each save $R_1$ at each outer end. |

## The common dilation

| Example | Section | Pages | Calculation | What to check |
| ---: | ---: | ---: | --- | --- |
| [92](ordinary-rh.pdf#page=155) | 17.1 | 155 | [One dilation for two choices of shifts](source/mixture.tex#L140) | With the interval and threshold from Section 1, $s=3/2$ passes both tests. |

## Calculations in Appendix C

- [Figure 36, p. 166](ordinary-rh.pdf#page=166). Two sites record a sum modulo 8. After adding separate records of the summands, compare rows on which the zero test differs. Removing the second summand leaves a pair of rows that excludes the proposed destination.
- [Section C.3, p. 169](ordinary-rh.pdf#page=169). Compare all six permutations used once with three cyclic shifts used twice each. The answer counts agree for one question. Two questions about the same hidden index distinguish the two lists. Theorem 99 uses a different word length for the cost estimates.

## Calculations in Appendix D

The proof of Theorem 1 ends on [page 161](ordinary-rh.pdf#page=161). Appendix D uses four consecutive coefficients to estimate a conjugate pair of zeros.

- [Section D.3, p. 173](ordinary-rh.pdf#page=173) bounds the truncation error in a finite sum over prime powers at $\alpha=24$. The intervals in the table enclose the estimates themselves.
- [Section D.4, p. 174](ordinary-rh.pdf#page=174) computes the estimates independently by series division at $\alpha=1$ and retains the Taylor coefficients needed for the next calculation.
- [Section D.5, p. 176](ordinary-rh.pdf#page=176) uses those coefficients and a bound on the tail to prove that the specified disk contains exactly one zero.
