# Scope of the Lean proofs

The [main theorem](../RH/RampMainSingle.lean) states Mathlib's `RiemannHypothesis` with no hypotheses. The [integer comparison](../RH/RampInteger.lean) supplies both the result on zeros and the [rational witnesses](../RH/RampWitness.lean). The [dependency check](../checks/RootsAudit.log) follows types and proof bodies from these statements. The [comparison with Mathlib](../checks/comparison/README.md) uses a reference file that imports only Mathlib.

## Numbered results

The [section guide](CORRESPONDENCE.md) follows all 61 numbered theorems, propositions, lemmas and corollaries. These counts describe how the written argument corresponds to the Lean development. The kernel checks formal proofs. Comparing the two mathematical arguments requires reading both.

| Where the linked declarations occur | Results | Scope |
| --- | ---: | --- |
| [Dependencies of the theorem on zeros](../checks/rh-dependencies.tsv) | 3 | The same statement is identified directly. |
| Same dependencies | 31 | The guide translates the notation, normalization or arrangement of the proof. |
| Same dependencies | 21 | The guide identifies the input cases or component estimates used in the proof. The table below specifies the scope. |
| [Additional witness declarations](../RH/RampWitness.lean) | 1 | [Corollary 4](map/01.md) supplies rational dilations. Its program and the theorem on zeros both use the integer comparison. |
| [Supplementary proofs](supplementary-links.tsv) | 5 | [Proposition 32](map/07.md), [Theorems 98 and 99 and Corollary 100](map/C.md), and [Proposition 101](map/D.md). These five results are outside the dependencies of the main conclusions. |

The [index check](check_correspondence.py) compares the links, declaration names and source digests with the saved dependency tables. After rebuilding the paper it also checks the printed labels. See the [recorded results](../checks/paper-scope.log). The 40 numbered examples are counted separately.

## Cases and component estimates used in the RH proof

| Results in the paper | What to check in Lean |
| --- | --- |
| [Lemmas 11, 12 and 16](map/04.md) | Repeat identical blocks, combine letters of different lengths supplied by powers of a common list, and separate prices at the chosen precision. The [supplement](../Supplement/Counting/Uniform.lean) derives the uniform comparison for a single target from the test at one length per precision. |
| [Lemmas 23–25](map/05.md) | Restrict to finite lists of degrees and apply the weighted count to the wire. The comparison of polynomial coefficients retains the original powers during translation and subtraction. |
| [Lemma 30](map/06.md) | Movement bounds and a positive common slack apply to a finite set of ceilings and distances. The text also describes the rational enumeration. |
| [Theorems 31 and 34](map/07.md), [Lemma 88](map/16.md) | The height comparison uses one geometric price for the integer targets and accounts for all selected primes. Digit recovery uses reduction at 2 with integer lifts. The text also treats several reduction primes and rational lifts integral at each specified prime. |
| [Propositions 37 and 38](map/08.md) | The first bound needs an injection for each old label. For the second, the proof uses binary words and height T². The lower bound of 1 − 4/(3T) bits per position implies the strict bound in the paper. |
| [Theorem 49](map/09.md) | The cost calculation uses a region between two rectangles. The formal proof transfers the depth estimate to a single strip. The text covers finite unions of polygons with disjoint dilates. |
| [Theorem 52, Proposition 53 and Lemmas 55 and 57](map/10.md) | The size bounds, free reading of the integer correction, and cost of each digit are separate estimates. The formal argument applies the tuple, support and splitting rules at the specified sizes. |
| [Theorem 68 and Corollary 69](map/12.md), [Theorem 71](map/13.md) | One strip of half-width 1/(16m¹²⁰⁰) works for all positions. On it the two expressions for the output give order m. At each prime the cost bound applies to the same requested coefficient table. |
| [Lemma 95](map/17.md) | The rightmost conjugate pair on the nearest circle and a bound for the remaining terms give the required estimate for consecutive degrees. The further calculation after removing the real pole is checked in the supplement for Proposition 101. |

## Steps shared by the written and formal arguments

- In [Section 10](map/10.md) each recorded bit is a digit of one corrected sum. The [bit identity](../RH/Digits/Carries/WholeDigits.lean#L45-L57) and [the final congruence](../RH/Digits/Assembly/WholeRead.lean#L80-L101) use the same integer, including for negative summands.
- In [Section 15](map/15.md) the [packing operation](../RH/Tensor/Regroup/Public.lean#L236-L237) includes both the reports and their rank rows with the interior records. The [input header](../RH/Tensor/Simulation/HostPacket.lean#L168-L195) is separate.
- In [Section 16](map/16.md) the [integer test](../RH/Prices/Height/Span.lean#L201-L285) keeps products of strictly positive total grade. The [subdivision into factors](../RH/Prices/Height/FiniteStock.lean#L140-L172) allows zero grade.
- In [Section 17](map/17.md) the [common sample](../RH/Analysis/PrimeCounts/BinaryMomentLength.lean#L107) bounds a block of degrees. The [phase estimate](../RH/Analysis/Poles/BinaryPeaksPhase.lean#L10) then chooses a degree at that sample.

## The finite list and its search

The proof of [Theorem 2](map/14.md) uses [one list fixed before choosing the prices](../RH/Digits/Recovery/PaymentEnd.lean). For every sufficiently accurate price row, some member of the list exceeds the reference by more than 13n. The exceptional set assumption would give one price row on which every member of this same list has excess below 4n.

The [search in Appendix B](map/B.md) takes the shifts and a nonnegative integer lower bound on the parameter A. It fixes the scale before trying successive depths. It uses the 13n estimate to prove termination. Its stopping test uses 16n log 2, which lies between 10n and 12n. The [certificate for all solutions](../Supplement/Sector/TicketSelected.lean) allows the selected member to depend on the prices. The [identification of a sector](../Supplement/Sector/TicketRates.lean) also keeps both vectors of degree totals. The search does not use the exceptional set assumption.

## Prime number theorem and the last step

The [prime table](map/14.md) uses the prime number theorem on finitely many intervals whose endpoints have fixed ratios. Appendix A cites Selberg's elementary proof. Lean uses a Tauberian estimate with nonvanishing on the line of real part one. The final argument about the zeros uses complex analysis in both versions.

## Additional calculations

- [Proposition 32](map/07.md) starts from the entries of a nonsingular integer matrix. [Integer row and column operations](../Supplement/Matrix/MatrixFromEntries.lean) give the diagonal entries and the forward and inverse changes of coordinates used for the price formula.
- [Lemma 65](map/11.md) follows by taking two monic remainders. The [divisibility proof](../RH/Coefficients/Score/PowerProjection.lean) is used in the main argument. The [three small calculations](../Examples/ReadingExamples.lean#L70) are checked separately.
- [Lemma 78](map/15.md) bounds the number of disk tables for any passing length in the prescribed range. The [main application](../RH/Tensor/Planar/PatchStraighten.lean) uses lengths divisible by the branching denominator. The [supplementary count](../Supplement/DiskCount.lean) takes powers before comparing the number of children with the available bound, so it also applies to intermediate lengths.
- The [midpoint computation](../Examples/MidpointDiagram.lean) checks both ways of counting the same cells, including equality at a boundary. The [worked calculations](../Examples/ReadingExamples.lean) check the individual identities and contributions used in the examples. Their small parameters need not satisfy the size hypotheses of the general construction.
- [Theorems 98 and 99 and Corollary 100](map/C.md) are consequences of the copying and permutation arguments. They have [independent checks](../checks/CopyAudit.log). The first requires additive records, while the requested function may be arbitrary. The second matches the bipartite matrices of the two outputs separately for each cut. The map in the corollary is chosen before the query strategy.
- [Proposition 101](map/D.md) assumes that the corrected series has a pole in the stated disk. Its [Lean proof](../Supplement/Recovery/RecoveryFromRH.lean) uses the theorem on zeros. It recovers the conjugate pair from four consecutive coefficients in the limit. The finite numerical example uses interval computations and a separate argument on paper.

[Example 29](map/06.md) uses the [triangle calculation](../RH/Geometry/Sharing/Polygon/Pair.lean) and a [finite subdivision](../RH/Geometry/Sharing/Polygon/Subdivision.lean). The [separate calculation](../Tests/RadiusAudit.lean) checks both increments in Figure 9.

The [verification records](../checks/README.md) distinguish these calculations from the three main conclusions.
