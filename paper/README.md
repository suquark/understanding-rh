# The paper and the formal proof

[Manuscript](ordinary-rh.pdf) · [Section and theorem index](CORRESPONDENCE.md) · [Pages by section](source/SECTIONS.md) · [TeX sources and checks](source/README.md) · [Lean verification](../docs/verification.md)

The manuscript, TeX sources and original figures are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [License and attribution](../README.md#license-and-attribution) for the scope and a suggested credit.

## Reading the argument

For a prime $p$, the proportion of integers divisible by $p$ exactly once is $d_p=(p-1)/p^2$. The manuscript bounds sums of $d_p\log p$ over sets of primes that depend on a dilation. [Figure 1](ordinary-rh.pdf#page=3) outlines the proof. [Figure 2](ordinary-rh.pdf#page=4) traces the dependence of the main theorems. [Figure 3](ordinary-rh.pdf#page=6) gives the order of the choices.

- [Section 1](CORRESPONDENCE.md#section-1) states the Riemann hypothesis and the integer test. The arithmetic construction chooses the scale before the cells are translated. A successful dilation can depend on the translations. [Section 1.3](ordinary-rh.pdf#page=9) compares two estimates on the same integer table.
- [Sections 2–5](CORRESPONDENCE.md#section-2) derive the cost of making an index available at several points. An index with two possible values costs one bit per unit of Euclidean distance between two points, up to a prescribed accuracy. The four-point argument supplies a nondegenerate triangle. Reflection gives a cost for recording the letters of a word in a new order.
- [Sections 6–7](CORRESPONDENCE.md#section-6) put the ordinary and prime-by-prime estimates on a common list of arrays. They also compare the cost of a polynomial calculation with the cost of the same calculation with the signal set to zero.
- [Sections 8–9](CORRESPONDENCE.md#section-8) build the table digit by digit. Recovering the digits puts a lower bound on the cost of at least one listed coefficient array. If all samples had excessive prime mass, divisibility would give a smaller upper bound for every array on that list. Section 9.7 gives the [finite searches](../docs/construction.md) and proves termination.
- [Section 10](CORRESPONDENCE.md#section-10) passes from the integer test to a smoothed sum. The zeros of the zeta function determine the poles of its generating function. The translations can change with the degree because the poles stay fixed. The proof ends on page 230 with the functional equation.

[Section 11](CORRESPONDENCE.md#section-11) gives consequences and a separate calculation using four successive coefficients. [Appendix A](CORRESPONDENCE.md#section-a) specifies the elementary tools for the arithmetic estimate. The implication about zeros uses complex analysis. [Appendix B](CORRESPONDENCE.md#section-b) describes the formal verification and links to the recorded checks.

## Reading the formal statements

The final declaration [ResidueGrowth.Grid.via_integer_test](../RH/Theorem.lean) has type `RiemannHypothesis` in Mathlib. Its proof uses the same integer comparison in the arithmetic theorem and in the analytic implication. The [dependency inventory](../inventory/declarations.tsv) records which project declarations the theorem actually uses.

There are three additional checks in [tools/Verification/Manuscript.lean](../tools/Verification/Manuscript.lean).

| Declaration | What is checked |
|---|---|
| `Manuscript.arithmetic_family` | At one computed exponent per input pair, every admissible interval choice has a sample satisfying the strict bound. |
| `Manuscript.prescribed_intervals` | Given a positive rational tolerance below one half and a lower bound for the scale, the fraction of complete geometric intervals lacking a successful sample is smaller than the tolerance. The estimate covers the union of the full closed cells, hence also the half-open cells of the abstract. |
| `Manuscript.bound_on_nearest_zero` | The integer comparison implies the required bound when a conjugate pair is uniquely nearest inside the disk. |

Each of these statements is checked separately. The [formal theorem](../RH/Theorem.lean) does not rely on the numerical examples. The [index](CORRESPONDENCE.md) gives representative declarations for each topic, with links to the precise source lines. Examples of differences in scope follow.

| Section | Written argument and Lean implementation |
|---|---|
| [1.2 and 9.7](CORRESPONDENCE.md#section-9) | The manuscript proves eventual validity at fixed inputs and gives a search over scales. Lean specifies one exponent before any choice of cells. The first passing exponent need not be the one specified in Lean. |
| [4.1–4.3](CORRESPONDENCE.md#section-4) | The frequency estimate uses a binary factorization in the manuscript and a trigonometric bound in Lean. A failed finite test at a given length is the required witness. The graph estimate uses face counts in the manuscript and flow spaces for part of the Lean proof. |
| [5.2](CORRESPONDENCE.md#section-5) | The arithmetic application uses a finite bound that persists on multiples of a common length. The limit for a fixed evaluation is a further consequence. |
| [6.2–6.4](CORRESPONDENCE.md#section-6) | The manuscript compares coefficients of two expansions of a tensor power. The Lean proof counts subsets recursively. In [Section 6.3.2](ordinary-rh.pdf#page=111) both proofs group the exact summands by their norms after applying all maps. Lean uses integer orders and caps the deficit at the largest precision needed. |
| [7.2–7.3](CORRESPONDENCE.md#section-7) | The paper proves the projection identity by approximation. Lean uses an explicit antiderivative. Both estimate the integral of the positive part of a difference of two profiles. In a sum they select a summand with the least intercept. |
| [8.7 and 9.1](CORRESPONDENCE.md#section-8) | The formal digit estimate allows an extra error of $n/128$. The separation in Section 9.7 allows this error. [PrimeCoefficient.lean](../tools/Verification/PrimeCoefficient.lean) checks the distinct scalar valuation example. |
| [10.3 and 11](CORRESPONDENCE.md#section-10) | In the paper a translation separates ties on the nearest circle. The formal deduction chooses the disk parameter to avoid ties. The real-pole calculation and numerical recovery in Section 11 are outside the Lean theorem. |

## Reproducing the checks

From the repository root, run

```sh
python3 -B paper/correspondence.py --trace Disk.primeGenerator
python3 -B paper/correspondence.py --trace ResidueGrowth.Ordinary.Listing.same_row --root supplement
sh paper/verify.sh
```

The first two commands find shortest paths through references in declaration types and bodies. The last rebuilds the paper, checks the examples, and compares the index with the formal inventory. Add `--exact` to compare the rebuilt PDF and section report byte for byte with the supplied ones in the [reference environment](source/README.md). See [checks.log](checks.log) for the results of the paper checks. The Lean checks have a [separate record](../inventory/verification/README.md).
