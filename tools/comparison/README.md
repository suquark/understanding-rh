# Checking the exported theorem against Mathlib

[Appendix E](../../paper/ordinary-rh.pdf#page=177) describes two questions about the proof. Does the proof have the right statement? Do the declarations it uses pass kernel checking? This directory gives a separate check of each question. The [record](../../checks/comparison/README.md) includes the tool versions, exit codes and export hashes.

## Reproduction

First run [the main verification](../../docs/verification.md) with the pinned Lean 4.34.1 and its Mathlib dependencies. Keep the same `RH_MATHLIB` if using a separate Mathlib tree. Also install the official Lean 4.35.0 release with its source directory and binaries. The comparison uses the [implementation of Lake's comparator](https://github.com/leanprover/lean4/blob/v4.35.0/src/lake/Lake/CLI/Check.lean) from this release.

From the root of this repository run

```sh
elan toolchain install leanprover/lean4:v4.35.0
python3 -B tools/comparison/verify.py
```

Set `CLI35` to the installation prefix if your Lean 4.35.0 installation is outside the default elan directory. Keep the project on Lean 4.34.1. The script prints the output directory under `.build/`. Allocate several gigabytes of temporary storage. The two reference exports alone occupy about 1.2 GB.

The default run compiles the open-strip corollary, exports both environments, compares them and invokes `leanchecker --from-export` on the proof. To include the other kernels in a single run, use the command below in place of the Python command above. The path to the Lean4Lean repository is an input to the optional last step.

```sh
git clone https://github.com/digama0/lean4lean.git /tmp/rh-lean4lean
python3 -B tools/comparison/verify.py --extra --lean4lean /tmp/rh-lean4lean
```

A cached Git archive of the two paths `Lean4Lean` and `LICENSE` at the pinned revision can be used with `--lean4lean-archive path/to/sources.tar`. The driver verifies its SHA-256 digest before extraction.

- `--extra` runs Nanoda, `leanchecker-paranoid`, `con-leche` and `con-ron` from the 4.35.0 installation.
- `--lean4lean PATH` builds the [compatible Lean4Lean kernel](https://github.com/digama0/lean4lean/tree/0985461090fdbfc0d69aaf3454bbf9fc25679431) from the named commit with Lean 4.34.1. It uses the C artifacts for Batteries at the revision in [libraries.tsv](../../inventory/libraries.tsv). [ReplayExport.lean](ReplayExport.lean) reads the same export, replays it starting in an empty environment and checks for all exported names and the type of the final theorem. The bundled Lean4Lean executable from 4.35.0 expects the newer primitive definition of `Decidable`. The [run record](../../checks/comparison/README.md) identifies the checker used for this export.

## What is compared

[Question.lean.in](Question.lean.in) imports only the Mathlib file defining the zeta function and the Riemann hypothesis. It expands the definition by reflexivity. Its final declaration supplies the question and deliberately has a placeholder for the proof. Only the question build issues the corresponding warning. The solution imports neither this file nor the comparison driver. [PrintedStatement.lean](PrintedStatement.lean) uses the actual solution to derive the assertion in Theorem 1.

The exporter reads project files with the compiler that wrote them. The script compiles the Lean 4.35.0 export writer with 4.34.1, omitting an unused parser import. It then runs the 4.35.0 reader on the resulting data. [CompareExports.lean](CompareExports.lean) calls `Lake.Check.compareAt` and `Lake.Check.checkAxioms` directly. It compares the theorem and its dependencies, checks the exact type and the two definitions `RiemannHypothesis` and `riemannZeta`, and checks the axiom list. It also verifies that the unproved question fails the axiom test and that adding an assumption to the target fails the statement comparison.

The procedure runs locally on the given sources. It does not invoke the sandbox of the Lake command. The exported proof checkers also check the referenced declarations in the installed libraries. The theorem still depends on the chosen mathematical definitions, the export process and the implementations of the checkers. These checks do not assess the written exposition or establish priority.
