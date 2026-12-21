# Understanding the Riemann Hypothesis

[An elementary bound for weighted prime sums in the tensor proof of the Riemann hypothesis](paper/ordinary-rh.pdf) by Siyuan Zhuang

[Proof in Lean](RH/Theorem.lean) · [Guide to the source](RH/README.md) · [Paper and Lean by section](paper/CORRESPONDENCE.md) · [Verification records](inventory/verification/README.md)

This paper gives an **elementary, constructive proof of a bound for weighted prime sums**. It specializes OpenAI's [arithmetic tensor argument](https://github.com/openai/math/tree/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026) to the Riemann zeta function. Classical complex analysis then gives the Riemann hypothesis.

The [Lean 4 proof](RH/Theorem.lean) establishes Mathlib's `RiemannHypothesis` without additional hypotheses. It proves that a family of integer tests succeeds on every admissible input and that this implies the assertion about the zeros.

## The arithmetic result

Fix $q=1{,}000{,}003$. Given a rational $0 \lt \epsilon \lt 1/2$ and an integer $N\ge 1$, the [algorithm](docs/construction.md) computes an integer $X \gt N$. Let $\tau=1+\epsilon$. For an explicit $\nu \gt 0$ depending only on $\epsilon$, consider the intervals $[\tau^j,\tau^{j+1}]$ contained in $[1,X^\nu]$, with $j=0,1,\ldots$. In all but an $\epsilon$-fraction of them the algorithm finds a rational $s$ satisfying

```math
\sum_{X \lt sp \le qX} \frac{(p-1)\log p}{p^2} \lt \log q + X^{-1/2+\epsilon},
```

where $p$ runs over primes. The same $X$ works when the interval $(1,q]$ for $sp/X$ is partitioned and the pieces are rescaled independently as in [Section 1](paper/CORRESPONDENCE.md#section-1). The successful choices of $s$ can change. Averaging over these rescalings gives the smoothed estimate used in [Section 10](paper/CORRESPONDENCE.md#section-10).

The scale and the dilations are selected by exact integer comparisons. The proof of termination applies to every input in the stated range. The paper gives no practical running time for the full construction.

The height comparison uses tensors over the rationals. All finite-field calculations take place in prime fields. The arithmetic proof also uses finite counting, finite-dimensional linear algebra, polynomials, Euclidean geometry and elementary real calculus. Its input from the prime number theorem is covered by Selberg's elementary proof. [Appendix A](paper/ordinary-rh.pdf#page=238) specifies the scope of this claim. The formalization uses classical logic and Mathlib.

## Reproduce the checks

Use Lean 4.34.1, Python 3.10 or later and a POSIX shell. From the root of the repository, run

```sh
lake exe cache get
python3 -B tools/library_sources.py
JOBS=3 sh verify.sh
```

For the theorem and its kernel replay alone, use `JOBS=3 sh verify.sh --theorem` in the last step. The full run also checks the supplementary results, the construction routines and the dependency index.

The [verification guide](docs/verification.md) covers existing Mathlib installations and the [separate comparison with Mathlib](tools/comparison/README.md). This repository contains all project sources, including those that retain an `OAI` namespace. The [manifest](lake-manifest.json) pins the external libraries. To rebuild the paper, see the [TeX instructions](paper/source/README.md).

## Citation

Siyuan Zhuang, [*An elementary bound for weighted prime sums in the tensor proof of the Riemann hypothesis*](paper/ordinary-rh.pdf), manuscript and Lean formalization, 2026. See [CITATION.cff](CITATION.cff) for machine-readable metadata. For the Lean proof, include the Git commit. Appendix B identifies the matching [source ledger](inventory/sources.tsv) by the SHA-256 prefix `b0a4d75c383beb6f`.

## License and attribution

The Lean sources and verification software are licensed under the [Apache License, Version 2.0](LICENSE). This includes the Lean, Python and shell programs that build and check the proof and manuscript. It also includes the comparison tools and the test statement template. The [source record](docs/sources.md), [notices](NOTICE) and [original license text](LICENSE-OpenAI) describe upstream and adapted material. Third-party dependencies retain their own licenses.

Siyuan Zhuang licenses the manuscript, its TeX sources and original figures under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). This grant covers both the version on `main` and [v1](https://github.com/suquark/understanding-rh/tree/cc3b0aa327e5ecb519720dcbf24da012e59f9a26). It supersedes the earlier statement in the v1 README. Third-party material remains subject to its own terms.

You may share and adapt the material, including for exercise sheets. Please credit the author, link to the source and license, and indicate any changes. For example,

> Adapted into exercises from Siyuan Zhuang, [*An elementary bound for weighted prime sums in the tensor proof of the Riemann hypothesis*](https://github.com/suquark/understanding-rh), under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The paper documents the sources of the argument, the author's contribution and the use of AI.
