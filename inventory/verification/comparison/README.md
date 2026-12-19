# Comparison with the Mathlib statement

[Appendix B](../../../paper/ordinary-rh.pdf#page=239) gives the mathematical statement. The [reproduction instructions](../../../tools/comparison/README.md) describe the default checks and the additional kernels. The [exit codes and timings](runs.tsv) refer to separate processes. The checks used macOS on Apple silicon, Lean 4.34.1 (proof and exporter), and Lean 4.35.0 (comparison and export tools). The version of [Mathlib](../../libraries.tsv) is `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Statement and proof

The [question](question.log) imports Mathlib alone. Its proof placeholder is deliberate. [CompareExports.lean](../../../tools/comparison/CompareExports.lean) treats it as the specification, then tests that it cannot pass as a proof. The solution has no access to the question module. The [expanded target](../target.log) and the [implication for the open strip](printed.log) were checked separately.

The [comparison](comparison.log) accepted the exact type `RiemannHypothesis`, compared the dependencies and found identical definitions of `RiemannHypothesis` and `riemannZeta`. Its two negative controls rejected the placeholder in the question and a modified conclusion with an extra premise. The solution depends only on `propext`, `Classical.choice` and `Quot.sound` as axioms.

We invoked the Lake comparator functions directly in the local environment, outside the submission sandbox. The exported declarations include the library proofs on which the theorem depends.

| Checker | Recorded result |
|---|---|
| [Lean kernel](kernel.log) | Accepted the exported solution |
| [Paranoid Lean kernel](paranoid.log) | Accepted the exported solution |
| [Nanoda](nanoda.log) | Exited successfully without diagnostics. See [exit codes](runs.tsv). |
| [Lean4Lean](lean4lean.log) | Replayed 91,066 declarations and found all 94,460 exported constants, including the theorem with the expected type |
| [con-leche](con-leche.log) | Accepted 91,066 declarations |
| [con-ron](con-ron.log) | Accepted 91,066 declarations |

A single declaration can introduce several constants, as happens for inductive types. The project [dependency counts](../README.md) follow references from the registered statements in the original environment. They count a different set of objects.

The reference export is 347,134,644 bytes. The proof export is 954,342,269 bytes. The [SHA-256 digests](SHA256SUMS) identify the two files generated after the clean build. All six checkers read the same proof export. Some checks ran concurrently, so the times overlap. The local driver initially stopped before starting Nanoda and con-leche because of a missing Python import. After fixing the driver, we ran those two checks against the same file and verified both export digests again. The exports can be regenerated locally.

## Lean4Lean compatibility

The [bundled 4.35.0 Lean4Lean executable](compatibility-lean4lean.log) stopped at `Nat.mod` because it expected `Decidable.intro`. Exporting `Nat.mod` from `Init.Prelude` alone under 4.34.1 reproduced [the same error](compatibility-mod.log). The definition of `Decidable` changed between [4.34.1](https://github.com/leanprover/lean4/blob/v4.34.1/src/Init/Prelude.lean#L964-L968) and [4.35.0](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Prelude.lean#L1146-L1152).

For the successful run we compiled [Lean4Lean commit 09854610](https://github.com/digama0/lean4lean/tree/0985461090fdbfc0d69aaf3454bbf9fc25679431) with Lean 4.34.1. [ReplayExport.lean](../../../tools/comparison/ReplayExport.lean) passed the same exported constants to this kernel without changing their contents. It checked for the presence of every exported name after replay and verified the type of the final theorem. The two 4.35.0 compatibility tests are recorded separately from the successful checks above.
