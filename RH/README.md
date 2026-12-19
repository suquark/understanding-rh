# The Lean proof

[Theorem.lean](Theorem.lean) proves `ResidueGrowth.Grid.via_integer_test : RiemannHypothesis`. This is the entry point for the entire argument.

The intermediate statement [`AllNatural`](IntegerTest/IntegerCut.lean#L55-L57) says that one finite test succeeds for every pair of integers $J\ge100000$ and $A\ge1$. For each pair, the test fixes the scale, then checks each admissible choice of cells and intervals. In each case the selected rational dilation must belong to the candidate list and satisfy an inequality between integers.

| Step | Statement | Source |
|---|---|---|
| Define the finite test | `naturalTest` | [IntegerCut](IntegerTest/IntegerCut.lean#L36-L42) |
| Prove the required bound for each choice of intervals | `checked_from_tables` | [Checked](IntegerTest/Rows/Checked.lean) |
| Deduce the integer inequalities | `from_rows` and `arithmetic_checks` | [Arithmetic](IntegerTest/Arithmetic.lean) and [Theorem](Theorem.lean) |
| Deduce the result about the zeros from `AllNatural` | `integer_check_suffices` | [FromIntegerTest](Analysis/FromIntegerTest.lean) |

The last implication uses the integer inequalities as its only hypothesis. The proof of `arithmetic_checks` supplies that hypothesis. [Theorem 1](../paper/ordinary-rh.pdf#page=2) states the consequence for the open strip. [PrintedStatement.lean](../tools/comparison/PrintedStatement.lean) derives that formulation from the Mathlib statement.

## From the paper to the modules

| Sections | Mathematical content | Selected sources |
|---|---|---|
| [1](../paper/CORRESPONDENCE.md#section-1) | The prime sets, the common scale and the integer test | [Primes](Primes/Grid/RationalStart.lean), [IntegerTest](IntegerTest/IntegerCut.lean) |
| [2](../paper/CORRESPONDENCE.md#section-2)–[4](../paper/CORRESPONDENCE.md#section-4) | Local linear maps, finite comparisons of tensor powers and the four-point inequality | [Tensor](Tensor/Comparison), [Prices](Prices/Planar) |
| [5](../paper/CORRESPONDENCE.md#section-5) | The cost of a shared index and the reflection argument for permutations | [Sharing](Geometry/Sharing), [Reflection](Geometry/Reflection) |
| [6](../paper/CORRESPONDENCE.md#section-6) | Tensor heights, local reductions and finite certificates | [Prices](Prices/Program), [Certificates](Certificates/Unified) |
| [7](../paper/CORRESPONDENCE.md#section-7)–[8](../paper/CORRESPONDENCE.md#section-8) | Recovery from powers, digit extraction and the lower bound | [Coefficients](Coefficients/Bose), [Digits](Digits/Recovery), [Bounds](Bounds/Lower) |
| [9](../paper/CORRESPONDENCE.md#section-9) | Divisibility, the upper bound and the comparison on the same integer table | [Coefficients](Coefficients/Payments), [Prime powers](Bounds/PrimePowers), [Assembly](IntegerTest/Assembly) |
| [10](../paper/CORRESPONDENCE.md#section-10) | Smoothed sums, translated coefficients and the nearest poles | [Translations](Analysis/Translations), [Poles](Analysis/Poles) |

[Finite](Finite) contains estimates for finite searches and sums. [Tactics](Tactics) contains supporting Lean tactics. The [paper index](../paper/CORRESPONDENCE.md) gives individual declarations and notes differences between the written and formal arguments.

## Supplementary checks

The theorem imports 1,622 project modules, counting its own file. [Supplement](Supplement) contains 98 further modules used to check properties of the construction. None of these is imported by [Theorem.lean](Theorem.lean). The [import check](../tools/entrypoints.py) verifies this division.

The [verification instructions](../docs/verification.md) describe how to check either the theorem alone or all 48 registered statements. The scripts in [tools/Verification](../tools/Verification) check the statement, the programs and selected calculations independently of the theorem build.
