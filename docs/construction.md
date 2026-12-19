# Computing the arithmetic data

[Section 9.7 of the paper](../paper/CORRESPONDENCE.md#section-9) describes two computations. The first enumerates scales and tests a finite list of prime inequalities. The second constructs the integer table and the finite systems of inequalities that prove the search terminates.

## Comparing two sets of primes

Suppose the candidate dilations select $\lbrace 2,3\rbrace$ and $\lbrace 2\rbrace$. To compare the sums of $(p-1)\log(p)/p^2$, use a common multiple $B=36$ of the squares of all selected primes. Each set contributes the integer

```math
Z_S(B)=\prod_{p\in S}p^{(p-1)(B/p^2)}.
```

The exponents of 2 and 3 are $36/4=9$ and $2(36/9)=8$. In Section 1.2, $U=Z_S(D)$ for $D$ equal to the product of the squares in $S$. At the common denominator 36 the integers are $2^9 3^8=3359232$ and $2^9=512$. The second is smaller. Taking logs and dividing by $36$ shows why this comparison gives the right order.

With $q=1000003$, $b=q^t$ and $m=b^J$, take the first minimum in the ordered list of dilations. The result must belong to that list. For its set $S$, put $D=\prod_{p\in S}p^2$ and $e=(2b+1)D$. The [integer test](../RH/IntegerTest/IntegerCut.lean) requires

```math
Z_S(D)(2m)^e\le q^D(2m+1)^e.
```

For $S=\lbrace 2\rbrace$ the last test can use $D=4$ and $Z_S(4)=2$. Raising the two sides to $36/4=9$ recovers the test at the common denominator. This explains why the program can use a different denominator after selecting the minimum. For the empty set both products are 1.

[Examples.lean](../tools/Verification/Examples.lean) checks small instances. For instance a test with dilations $3/4,3/2$ selects the prime sets $\lbrace 3\rbrace,\lbrace 2\rbrace$. The integers $3^8,2^9$ give the second dilation. This illustrates the selection rule at small parameters. It does not run the complete construction at the large scales of the theorem.

## From the parameters of the abstract to the finite test

For a positive integer $N$ and a rational $0 \lt \epsilon \lt 1/2$, choose

```math
J=\max(100000,\lceil 26/\epsilon\rceil),\qquad
A=\max(N,\lceil 2J/\epsilon\rceil).
```

Use these two integers to fix $b=q^t$ as described below. Then $X=b^{2J+100}$ and $\nu=1/(2J+100)$ give $X^\nu=b$. Count the complete intervals $[(1+\epsilon)^j,(1+\epsilon)^{j+1}]$ in $[1,b]$ by successive rational multiplication, starting at $j=0$. The increasing powers eventually exceed $b$.

For each allowed translation of the cells, mark an interval if none of its sample points passes the strict prime bound of the abstract. The statement [Manuscript.prescribed_intervals](../tools/Verification/Manuscript.lean) bounds the number of marks by less than $\epsilon$ times the total number of intervals. It covers both ends of each cell. Removing a left endpoint can only decrease the sum. The choices of cells can change the marked intervals. They leave $X$ fixed.

This check is separate from the implication about zeros, which needs just the integer inequality in the previous example.

## The order of computation in Lean

1. **Fix the scale.** Given natural numbers $J\ge100000$ and $A \gt 0$, [Ordinary.start](../RH/Primes/Grid/RationalStart.lean) computes $t$ from these two integers. No interval data enter this choice. The paper proves eventual validity for fixed $J,A$ and, in Section 9.7, separately searches for the first legal exponent passing the integer tests. Passing those tests alone does not give the tensor certificates at that first exponent. The formal construction uses its specified exponent throughout.
2. **Find a common length.** [Length.trial](../RH/Geometry/Reflection/Length/MirrorProgram.lean) tries natural numbers $u=0,1,\ldots$. If `Nat.unpair u` gives $(a,l)$, the proposed length is $a+1$ and the search uses the first $l$ finite conditions. All required sizes must pass together. The common length theorem gives some suitable length and a sufficiently long prefix for it. The procedure returns the length from the first successful code. This need not be the least possible length.
3. **Form the table.** [copies](../RH/IntegerTest/Assembly/ResolveLength.lean) uses that length. [formula and table](../RH/IntegerTest/Assembly/DirectClock.lean) then form an arithmetic expression and the integer table. Section 8 describes the operations on digits. The digit table is fixed before the intervals. The lists of coefficient matrices used to test that table can depend on the intervals.
4. **Enumerate the interval choices.** [Listing.list](../RH/Supplement/Rows/CaseList.lean) sorts the finite set by its injective natural number encoding. Index $i$ starts at zero. Each valid choice occurs once. The paper uses a different enumeration of the same kind of finite data. Coverage suffices even when the two enumerations assign different indices.
5. **Request a comparison.** [Listing.query](../RH/Supplement/Rows/QueryRow.lean) takes `J A i offset floor`. An invalid parameter pair or an out-of-range index returns `none`. At a valid index [run](../RH/IntegerTest/Assembly/ResolveSearch.lean) determines a starting scale $k_0$ and a finite test at each proposed pair of bounds. The scale in the reply is $k=k_0+\mathrm{offset}$. To require $k\ge H$, one can use offset $H$.
6. **Search and verify.** [Request.pair](../RH/Supplement/Rows/RowProposal.lean) tries the codes $u=0,1,\ldots$ in order. Decode $u$ as a row bound and a prefix length. Require both to be at least `floor` and apply [certify](../RH/Bounds/Choices/PeakJoint.lean). The row list must be nonempty. The finite constraints must exclude simultaneous failure of its lower bounds, and the required residue tests must pass. The first accepted code fixes both bounds. [delivered](../RH/Supplement/Rows/QueryRow.lean) states precisely what the reply contains and checks the assignment and the residue calculation.

The variables in the finite inequalities stand for possible tensor values. The calculation never asks for the value of a spectral functional on a tensor. Different feasible assignments can satisfy different rows.

## Termination of the certificate search

Fix the intervals and a scale at least $k_0$. [Fixed](../RH/Bounds/Choices/RoofSearch.lean) states that all sufficiently large row bounds work with all sufficiently long prefixes. The required prefix length may depend on the row bound. A search over paired codes therefore reaches a successful pair, even without knowing either threshold. For each fixed list the proof uses finite price constraints. A proposed failure can be excluded by a finite batch of tests. Projecting those tests onto the selected columns gives the required inequalities at a sufficiently small positive tolerance. The [joint feasibility test](../RH/Bounds/Choices/FiniteJoint.lean) and the [precision bounds](../RH/Bounds/Choices/FiniteOnePrecision.lean) explain the order of these choices. The search tests a candidate with integer and rational operations.

If every dilation violated the arithmetic estimate, [Excludes](../RH/Bounds/Choices/CounterRow.lean) would hold. At every sufficiently large scale it would forbid the exclusion test for **every** row bound and prefix length. [contradict](../RH/Bounds/Choices/CounterMatch.lean) chooses a scale large enough for both conclusions. [checked_from_tables](../RH/IntegerTest/Rows/Checked.lean) uses the contradiction. This is where termination at arbitrarily large requested scales matters.

The [final proof](../RH/Theorem.lean) uses the resulting family of integer tests. The [combined query](../RH/Supplement/Rows/Joined.lean) is an additional way to inspect one interval choice, a finite certificate and a prime comparison at a requested accuracy. The proof uses the universal statement about the tests. A reader can inspect the outputs separately. See the [program list](../inventory/programs.tsv) and [checked statements](../inventory/roots.tsv) for the scope of the supplementary verification.
