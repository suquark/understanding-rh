# Verification record

These results refer to the sources in this release. The [verification guide](../../docs/verification.md) gives the commands and the [library comparison](library-sources.log) covers nine packages and 9,816 files. The [export comparison](comparison/README.md) independently checks the target against Mathlib and the proof against several kernels.

## Clean build and replay

We built all 1,719 project modules with Lean 4.34.1 on macOS on Apple silicon. The [build](compile.log) started with no cached project modules. The external libraries were already compiled. The [compiler messages](warnings.log) cover the 11 modules with output.

The first program inventory check found an obsolete private name for `ExactPrice.Offset.Roster.ordered` after the module move. We corrected its entry in [roots.tsv](../roots.tsv) and regenerated the dependency indexes. The Lean sources did not change. We then ran `JOBS=5 sh verify.sh` with the distributed files. The [full run](verify.log) verified the receipts of all 1,719 modules, checked the indexes and replayed the theorem and the combined set of statements. See [verify.sh](../../verify.sh) for the order of the checks.

| Quantity | Observation |
|---|---:|
| Project modules built with one Lean thread per worker | 1,719 |
| Maximum concurrent compilers | 5 |
| Version check to last project module exit | 15 min 7 s |
| Verification with existing receipts, including both kernel replays | 3 min 11 s |
| Largest individual compiler footprint | 0.62 GiB |
| Largest simultaneous compiler footprint | 2.27 GiB |
| Largest sampled sum of compiler resident set sizes | 14.65 GiB |
| Largest physical footprint of a subsequent Lean check | 1.05 GiB |

The [module measurements](build.tsv) and [check measurements](checks.tsv) refer to the clean compilation and the final verification run respectively. The compiler pool excludes concurrent experiments and the separate export checkers. Shared mappings may be counted more than once in resident memory. These measurements exclude library compilation. Compiler times overlap. The two entries for `Replay.lean` refer to the theorem alone and to all registered roots, in that order.

## Results

- [The exact statement](target.log) gives the type and axioms. The kernel replay checks [the final theorem](replay-integer.log) and [all 48 roots](replay-union.log), including the final theorem. The [declaration inventory](live.log) and the [index](../declarations.tsv) count project declarations separately from library dependencies.
- [Manuscript](manuscript.log) and [PrimeCoefficient](prime-coefficient.log) give further checked statements. [Runtime](runtime.log) traces 64 programs with 5,523 reachable compiled names and 42 listed externals.
- [Computed examples](examples.log), [crossings](crossing-example.log), [column identities](columns.log) and [independent expansion](column-tests.log) check specified finite cases. The assertions in [BitFee.lean](../../tools/Verification/BitFee.lean) are silent on success.
- The [paper log](../../paper/checks.log) records the separate checks of numerical examples, dependencies, section and figure links, Lean references, and reproduction of the PDF.

The arithmetic theorem holds for all admissible inputs. These measurements do not estimate the time required to run the arithmetic algorithm on inputs at the scales in the theorem.
