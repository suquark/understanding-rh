# Understanding the Riemann Hypothesis

[**A constructive bound for weighted prime sums in the tensor proof of the Riemann hypothesis**](paper/ordinary-rh.pdf)

Siyuan Zhuang · Version 2 · [Changes from version 1](#changes-from-version-1)

[Proof in Lean](RH/RampMainSingle.lean) · [Paper and Lean by section](paper/CORRESPONDENCE.md) · [Guide to the source](RH/README.md) · [Verification records](checks/README.md)

The paper gives an **elementary and constructive proof of an estimate for weighted prime sums**. It specializes OpenAI's [arithmetic tensor argument](https://github.com/openai/math/tree/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026) to the Riemann zeta function. The deduction about zeros uses complex analysis.

The [reading guide](paper/READING.md) explains how digit recovery and divisibility give bounds on the same coefficient tables. The [index of 40 worked examples](paper/EXAMPLES.md) links each calculation to the paper and its TeX source. The [verification note](checks/reading.md) links the estimates to the individual checks.

## The arithmetic result

Given a rational $0 \lt \epsilon \lt 1/2$ and an integer $N\ge 1$, the [algorithm](docs/construction.md) computes a power of two $X \gt N$. Put $\tau=1+\epsilon$. For an explicit $\nu \gt 0$ depending only on $\epsilon$, consider the intervals $[\tau^j,\tau^{j+1}]$ contained in $[1,X^\nu]$, with $j=0,1,\ldots$. In all but an $\epsilon$-fraction of them the algorithm finds a rational dilation $s$ in the interval with

```math
\sum_{X \lt sp \le 2X}\frac{(p-1)\log p}{p^2} \lt \log 2 + X^{-1/2+\epsilon},
```

where the sum runs over primes. The algorithm tests rational endpoints by integer arithmetic. The [stronger statement](paper/ordinary-rh.pdf#page=9) allows a separate power-of-two shift for each cell of the interval. The same $X$ works for all permitted shifts. The exceptional intervals and the returned points may change.

## Changes from version 1

| Step | [Version 1](https://hexagonmath.org/2612.04488v1) · 240 pages | Version 2 · 179 pages |
| --- | --- | --- |
| Range of the prime sum | $X \lt sp \le 1\,000\,003X$ | $X \lt sp \le 2X$ |
| Digit recovery | Early and late digits required separate arguments. | [One integer construction](paper/ordinary-rh.pdf#page=72) works at every position. The term at position $i$ is divisible by $2^i$, so it leaves the lower bits unchanged. |
| Choice of dilation | For each allowed family of intervals and choice of shifts, the proof found a suitable $s$. | [Theorem 2](paper/ordinary-rh.pdf#page=8) bounds the logarithmic length of the entire set of exceptional dilations, uniformly in the shifts. |
| Deduction about zeros | The choice of intervals depended on which power series coefficient was being estimated. | [Section 17](paper/ordinary-rh.pdf#page=153) fixes one rational dilation for a block of consecutive coefficients, then chooses which coefficient to use. |

Each coefficient can have a different set of exceptional dilations. On the $\log s$ axis, the sum of their lengths is less than the length of the interval available. This leaves a common choice of $s$ for the whole block.

[Appendix C](paper/ordinary-rh.pdf#page=166) adds a convex hull criterion for free copying when the original records are additive. It also shows that two copying tasks can have different costs even when their matrices agree up to row and column permutations for every bipartition of the sites.

## How the estimate is proved

The indices of an integer coefficient table are placed at points in the plane. A linear map acts on the indices at one point. Recovering binary digits forces a lower bound on the cost of producing at least one table in a finite list. If the exceptional set of dilations were too large, prime divisibility would bound the cost of every table on that same list strictly below this lower bound.

The [two polynomial remainders](paper/ordinary-rh.pdf#page=96) give the divisibility bound. The [change of columns](paper/ordinary-rh.pdf#page=117) recovers the digits and retains a common index at the two sites.

[Appendix A](paper/ordinary-rh.pdf#page=163) specifies the elementary tools and the termination argument. The arithmetic proof uses finite systems of tensor comparisons, rational tensors for the height comparison and prime fields for its finite-field calculations. It can use the elementary prime number theorem. Lean obtains the needed estimate by a Tauberian argument. The sizes of the auxiliary tables and the endpoint lists make a full numerical run impractical.

[Notation](paper/ordinary-rh.pdf#page=3) · [Outline](paper/ordinary-rh.pdf#page=5) · [Structure of the proof](paper/ordinary-rh.pdf#page=6) · [Dependencies](paper/ordinary-rh.pdf#page=162) · [Figures](paper/FIGURES.md) · [Sections](paper/source/SECTIONS.md) · [Scope of the formalization](paper/SCOPE.md) · [Digit cost certificate](paper/ordinary-rh.pdf#page=164) · [Copying and bipartite comparisons](paper/ordinary-rh.pdf#page=166) · [Estimating conjugate zeros](paper/ordinary-rh.pdf#page=171) · [Lean verification](paper/ordinary-rh.pdf#page=177)

## Reproduce the checks

The [main theorem](RH/RampMainSingle.lean) has exactly Mathlib's type `RiemannHypothesis`. The [integer test](RH/RampInteger.lean) and [rational witnesses](RH/RampWitness.lean) have separate statements. The [export comparison](checks/comparison/README.md) checks the theorem against an environment importing only Mathlib.

Use Lean 4.34.1, the pinned Mathlib revision, a POSIX shell and Python 3.10 or newer. From the repository root, obtain the libraries and run the project checks.

```sh
lake exe cache get
JOBS=2 sh verify.sh
```

Use `sh verify.sh main` for the [proof and witnesses](RH/) alone. The default command also checks the [supplementary results](Supplement/), [worked examples](Examples/) and [regression tests](Tests/).

If you already have the pinned libraries, set `RH_MATHLIB` to the compiled Mathlib directory and omit the first command. The [verification guide](docs/verification.md) gives the checks for the auxiliary constructions, manuscript and exports.

## Citation and licenses

Please identify the manuscript version and the Git commit when reporting a check. The [Hexagon record](https://hexagonmath.org/2612.04488v1) for version 1 gives the earlier title and submission history. See [citation metadata](CITATION.cff), [sources](docs/sources.md) and [author contributions and AI assistance](paper/source/literature.tex).

The Lean code and verification software are licensed under [Apache-2.0](LICENSE). The [notices](NOTICE) and [upstream license](LICENSE-OpenAI) identify adapted material. The manuscript, TeX sources and original figures are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), including the [first version](https://github.com/suquark/understanding-rh/tree/cc3b0aa327e5ecb519720dcbf24da012e59f9a26). Third-party material retains its own terms.
