# The written proof and its Lean formalization

The [theorem on zeros](../RH/RampMainSingle.lean) and the [two rational witness theorems](../RH/RampWitness.lean) use the [same integer comparison](../RH/RampInteger.lean). The [three-root replay](../checks/replay.log) checks these conclusions independently of the matrix calculations, the search for a list of sectors, the copying and permutation results and the recovery of a pair of zeros.

The tables locate the 61 numbered results, 40 worked examples and 187 numbered equations, together with selected headings. Each number opens the TeX at its definition. The Lean links give the corresponding declarations. The scope column specifies the cases used in the application and any differences in the statements or their proofs. The correspondence is a guide to the argument. Kernel checking covers the formal statements.

[Scope of the proofs](SCOPE.md) · [Full declaration names](anchors.tsv) · [Index check](check_correspondence.py) · [37 figures](FIGURES.md) · [Worked examples](EXAMPLES.md) · [Printed section starts](source/SECTIONS.md)

[Notation](ordinary-rh.pdf#page=3) · [Proof outline](ordinary-rh.pdf#page=6) · [Theorem dependencies](ordinary-rh.pdf#page=162)

## Part I. Prime sums and integer tables

| Section | First page | Topic |
|---|---:|---|
| 1 | [5](ordinary-rh.pdf#page=5) | [The Riemann hypothesis and a bound for prime sums](map/01.md) |
| 2 | [10](ordinary-rh.pdf#page=10) | [Recovering integers from their powers](map/02.md) |
| 3 | [12](ordinary-rh.pdf#page=12) | [Local linear maps on coefficient tables](map/03.md) |

## Part II. Geometry and arithmetic of tensor comparisons

| Section | First page | Topic |
|---|---:|---|
| 4 | [15](ordinary-rh.pdf#page=15) | [Finite comparisons and prices](map/04.md) |
| 5 | [25](ordinary-rh.pdf#page=25) | [Euclidean distances from the prices of shared bits](map/05.md) |
| 6 | [40](ordinary-rh.pdf#page=40) | [Shared indices and the perimeter of the convex hull](map/06.md) |
| 7 | [45](ordinary-rh.pdf#page=45) | [Tensor heights and reduction modulo primes](map/07.md) |

## Part III. The cost of recovering binary digits

| Section | First page | Topic |
|---|---:|---|
| 8 | [52](ordinary-rh.pdf#page=52) | [The cost of recording a permuted word](map/08.md) |
| 9 | [57](ordinary-rh.pdf#page=57) | [Recovering field elements from polynomial coefficients](map/09.md) |
| 10 | [70](ordinary-rh.pdf#page=70) | [A lower bound for the cost of recording successive bits](map/10.md) |

## Part IV. Divisibility and the prime sum estimate

| Section | First page | Topic |
|---|---:|---|
| 11 | [96](ordinary-rh.pdf#page=96) | [Prime divisibility from polynomial congruences](map/11.md) |
| 12 | [102](ordinary-rh.pdf#page=102) | [Multiplicity for the translated integer rows](map/12.md) |
| 13 | [106](ordinary-rh.pdf#page=106) | [Upper bounds for integer coefficient tables](map/13.md) |
| 14 | [114](ordinary-rh.pdf#page=114) | [Digit recovery and the exceptional set](map/14.md) |

## Part V. The four-site obstruction and the height inequality

| Section | First page | Topic |
|---|---:|---|
| 15 | [120](ordinary-rh.pdf#page=120) | [A lower bound on the number of side tables](map/15.md) |
| 16 | [141](ordinary-rh.pdf#page=141) | [The product inequality for local tensor prices](map/16.md) |

## Part VI. Zeros of the Riemann zeta function

| Section | First page | Topic |
|---|---:|---|
| 17 | [153](ordinary-rh.pdf#page=153) | [Proof of the Riemann hypothesis from the prime sum bound](map/17.md) |

## Appendices

| Section | First page | Topic |
|---|---:|---|
| A | [163](ordinary-rh.pdf#page=163) | [Constructivity and the scope of the elementary argument](map/A.md) |
| B | [164](ordinary-rh.pdf#page=164) | [A finite certificate for the cost of digit recovery](map/B.md) |
| C | [166](ordinary-rh.pdf#page=166) | [Free copying and bipartite comparisons](map/C.md) |
| D | [171](ordinary-rh.pdf#page=171) | [Estimating conjugate zeros from four coefficients](map/D.md) |
| E | [177](ordinary-rh.pdf#page=177) | [Formal verification in Lean](source/verification.tex) |

## Supplementary results

The [index of supplementary links](supplementary-links.tsv) includes the [nine conclusions about the certificate](../inventory/sector-roots.txt) checked by the [sector replay](../checks/sector-replay.log). The [copying replay](../checks/copy-replay.log) covers [13 supplementary roots](../inventory/copy-roots.txt) in Appendix C. The remaining links include the [midpoint count](../Examples/MidpointDiagram.lean), the [bound on disk tables](../Supplement/DiskCount.lean) and the [worked examples](../Examples/ReadingExamples.lean). The [example replay](../checks/example-replay.log) checks these calculations separately from the main proof.

## How to read the entries
Each entry links to a numbered statement or calculation in the paper and to the declarations that implement it. The final theorem can be found in [RampMainSingle.lean](../RH/RampMainSingle.lean). The [scope notes](SCOPE.md) explain which hypotheses are used in the arithmetic application.

| Mark | What the link establishes |
| --- | --- |
| Same statement | The indicated assertion has a direct Lean counterpart. |
| Reformulation | The proof uses the same estimate in a different notation, normalization or arrangement of intermediate steps. |
| Special case | Lean proves the assertion needed for this application. Read the entry for the restricted inputs or hypotheses. |
| Different argument | The two derivations differ at the indicated intermediate step. |
| Witness theorem | This result is among the conclusions checked alongside the theorem on zeros. |
| Supplementary Lean result | The named result has a separate proof outside the dependencies of the three main conclusions. |
| Separate Lean proof | This calculation has a separate Lean proof among the tests. |
| Separate check | The link checks a computation or a subsidiary assertion. |
| On paper | The written argument gives this calculation. |

The [three main conclusions](../checks/replay.log) use the integer comparison. The proof of the comparison chooses a finite list before the prices. [Appendix B](map/B.md) uses the same lower estimate to prove termination of the [search for a list](../Supplement/Sector/TicketSearch.lean). The [four-coefficient calculation](../Supplement/Recovery/RecoveryFromRH.lean) uses the theorem on zeros after that theorem is proved.

The tests verify declarations or computations. The description of how each formula corresponds to them is a reading guide.
