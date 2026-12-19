# Verifying the formal proof

Run commands from the directory containing [verify.sh](../verify.sh). The [setup instructions](../README.md#reproduce-the-checks) specify the libraries. The Lean check uses Python's standard library. The [paper checks](../paper/source/README.md) also need TeX, Poppler and the listed Python packages.

## The theorem and the construction checks

The target is [ResidueGrowth.Grid.via_integer_test](../RH/Theorem.lean). It has type `RiemannHypothesis` from Mathlib. [Target.lean](../tools/Verification/Target.lean) expands that proposition and the intervening family of integer tests by definitional equality. It prints the axioms of the two component theorems and the conclusion.

| Check | Project modules under `RH/` | Physical lines | Reachable project declarations |
|---|---:|---:|---:|
| Theorem | 1,622 | 167,151 | 22,403 |
| Theorem and construction checks | 1,720 | 174,114 | 23,532 |

Module counts follow imports. Physical lines include comments, blank lines and other declarations in those modules. The last column follows individual references in types and bodies. It includes generated declarations. The counts exclude Mathlib, the scripts in [tools](../tools) and the paper. The 98 additional modules in [Supplement](../RH/Supplement) let readers check further properties of the construction. [The import check](../tools/entrypoints.py) verifies that the main theorem imports no module from that directory and that every other module under `RH/` belongs to its import graph.

## Reproduction

~~~sh
python3 -B tools/library_sources.py
JOBS=3 sh verify.sh
~~~

To check the theorem alone use `sh verify.sh --theorem`. A fresh extraction contains no project build products. The [builder](../tools/build.py) checks source, import and output digests before it reuses compiled files from `.build`. A fresh extraction is preferable after changing the installed libraries. Lower `JOBS` if memory is limited. The [macOS monitor](../tools/lean_guard.py) samples memory and can stop a run under pressure.

### The kernel check

[Replay.lean](../tools/Replay.lean) collects the project constants and constructs a new environment from the external library imports. It checks that the conclusion has the required type, that the former upstream endpoint is absent and that the installed libraries do not already provide the target declaration. It examines dependencies in types and bodies, including opaque bodies when present. On a reachable path it rejects partial or unsafe constants, missing definition or theorem bodies, and axioms other than `propext`, `Classical.choice` and `Quot.sound`. This excludes `sorryAx`.

The tool passes the local safe declarations to the Lean kernel for replay and checks that the final theorem has the original type and proof term. The reports distinguish the [theorem](../inventory/verification/replay-integer.log) from the [combined check](../inventory/verification/replay-union.log) with 47 extra roots. The printed counts of unreachable unsafe or partial auxiliary entries refer to excluded implementation details. They do not occur in the dependency closure of the checked roots.

The installed Lean toolchain and the compiled libraries are trusted inputs. The [library source comparison](../tools/library_sources.py) checks the file sets and digests specified by [libraries.tsv](../inventory/libraries.tsv). The kernel replay checks the project against these installed libraries. It does not rebuild the libraries.

### The target in a second environment

[Appendix B](../paper/ordinary-rh.pdf#page=239) describes the statement. [PrintedStatement.lean](../tools/comparison/PrintedStatement.lean) derives the implication for the open strip from the actual final theorem. A [second statement](../tools/comparison/Question.lean.in) uses only Mathlib. It is built in isolation and supplies no proof to the project.

The [comparison driver](../tools/comparison/CompareExports.lean) calls the comparator functions in Lean 4.35.0 directly. It compares the targets and checks the exported axioms. Independently of the project replay, the export checkers read the proofs of the library dependencies as well. See the [reproduction instructions](../tools/comparison/README.md) and [comparison results](../inventory/verification/comparison/README.md). These are local checks of the specified files. The procedure does not sandbox an untrusted submission.

### The route from the construction to the theorem

[Declarations.lean](../tools/Declarations.lean) extracts references from the compiled files. [index.py](../tools/index.py) checks that both branches use the same integer test and that the arithmetic branch reaches the tensor construction, search and contradiction. It also checks source digests and compares the regenerated records with [modules.tsv](../inventory/modules.tsv) and [declarations.tsv](../inventory/declarations.tsv). A module import alone does not show that the theorem uses a particular lemma.

For [Section 6.3.2](../paper/ordinary-rh.pdf#page=111), the index checks that the construction of a local approximation uses [LeafCut.offer](../RH/Prices/Program/H17Cut.lean#L164) and [LeafCut.cuts](../RH/Prices/Program/H17Cut.lean#L146) in the proof bodies. It also checks the use of the rational coefficient field and the prime-field factorization. These links locate the relevant steps. Classifying the mathematical tools of the written proof requires a separate reading of the argument.

The exporter sees 35,370 records in the module data. When a declaration occurs in a module other than its recorded owner, the index counts it only at its owner. This leaves 35,157 local declarations. Of these, 22,403 occur in the theorem's dependency graph and another 1,129 occur in the graph for the additional checks. The remaining 11,625 include generated declarations and other results in the imported modules. The `scope` column distinguishes these three cases.

The full command checks [48 statements](../inventory/roots.tsv), including the final theorem. Separately, [Runtime.lean](../tools/Verification/Runtime.lean) follows the compiled intermediate representation of [64 named programs](../inventory/programs.tsv). It checks for missing code, calls with the prefixes `Classical` and `Real`, and external calls outside the [recorded list](../inventory/externals.tsv). This examines the compiled call graph. The mathematical proof of termination and the kernel check have different roles. No computation at the full parameter sizes is claimed.

### Examples and text

[Examples.lean](../tools/Verification/Examples.lean) checks individual operations on small data. [Manuscript.lean](../tools/Verification/Manuscript.lean) checks the order of interval choices, the estimate on the fraction of geometric intervals with no successful sample and the deduction of the nearest-pair bound from the integer comparison. [PrimeCoefficient.lean](../tools/Verification/PrimeCoefficient.lean) checks the scalar valuation bound and its equality case. [BitFee.lean](../tools/Verification/BitFee.lean) checks values on three small systems. These are review aids. The [section guide](../paper/CORRESPONDENCE.md) distinguishes the paper's reasoning from the checked dependencies. Run `sh paper/verify.sh` to check the finite examples, labels and section links in the paper. Use `--exact` for a byte comparison in the reference environment.

The [build record](../inventory/verification/README.md) explains the scope and measurements of this run.
