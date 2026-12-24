# Checking the exported Riemann hypothesis

The [driver](../../tools/comparison/verify.py) exported the statement and the proof from separate environments. The [reference template](../../tools/comparison/Question.lean.in) imports only `Mathlib.NumberTheory.LSeries.RiemannZeta`. Its proof placeholder gives the expected [warning](question.log). This input never enters the solution.

The [comparison](comparison.log) accepted `RampSingleBand.from_binary_tables : RiemannHypothesis` with no added premises. It checked the dependencies of the statement and the definitions of `RiemannHypothesis` and `riemannZeta` against the reference. It found only `propext`, `Classical.choice` and `Quot.sound` in the proof export. It rejected both the reference placeholder as a proof and a modified statement with an extra premise. The [open-strip corollary](../../tools/comparison/PrintedStatement.lean) is the displayed claim of Theorem 1. Its [type and axiom list](printed.log) were checked with the project proof.

## Runs on the same proof export

All six commands read the same solution file. See the [exit codes and elapsed seconds](runs.tsv), [export sizes and SHA-256 digests](exports.tsv), [tool versions](versions.txt) and [reproduction instructions](../../tools/comparison/README.md).

| Check | Result |
|---|---|
| [Lean checker](kernel.log) | Accepted the export |
| [Lean checker in paranoid mode](paranoid.log) | Accepted the export |
| Nanoda | Exited successfully with no messages |
| [con-leche](con-leche.log) | Accepted 85,120 declarations |
| [con-ron](con-ron.log) | Accepted 85,120 declarations |
| [Lean4Lean](lean4lean.log) | Replayed 85,120 declarations from an empty environment and checked all 88,178 exported constants |

An inductive declaration can introduce several constants. The export includes referenced library declarations. The [project counts](../README.md) follow the proof's dependencies within the project and therefore have a different scope.

The proof and Mathlib were compiled with Lean 4.34.1. We used the Lake comparison functions and export checker tools from Lean 4.35.0. To match the primitives of the proof compiler, the driver built [Lean4Lean revision 09854610](https://github.com/digama0/lean4lean/tree/0985461090fdbfc0d69aaf3454bbf9fc25679431) with Lean 4.34.1. [ReplayExport.lean](../../tools/comparison/ReplayExport.lean) checks the presence of every exported name and the type of the result.

This run used a local Git archive of the pinned Lean4Lean revision. The driver checked the cached archive against the SHA-256 digest of that revision before building the checker. All export and checking steps were unchanged. Archive SHA-256 was `1406c71d657ab526db1c3d45246964d9dd8b027d4166bc40694ef2845f054ca4`. The large export files can be regenerated from the sources. The checks concern the formal theorem and the compiled declarations. The [correspondence with the paper](../../paper/CORRESPONDENCE.md) requires separate mathematical review.
