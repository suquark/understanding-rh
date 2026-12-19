# Verification record

The [verification guide](../../docs/verification.md) gives the commands. The [library comparison](library-sources.log) covers nine packages and 9,816 files. The [export comparison](comparison/README.md) checks the target against a statement built with Mathlib alone.

## Build and replay

The [build](compile.log) started with an empty project cache and compiled libraries. It used Lean 4.34.1 on macOS on Apple silicon. An interruption left 994 complete module receipts. The second run checked the sources, import hashes and compiled outputs for all 994 before compiling the remaining 726 modules. It compiled the five interrupted modules again. All 1,720 project modules were built from source. The [compiler messages](warnings.log) cover the 11 modules with output.

We regenerated the declaration index and ran `JOBS=5 sh verify.sh`. The [full run](verify.log) checked all 1,720 receipts, the dependency indexes, the individual theorem and the combined set of 48 statements. In particular, the arithmetic proof reaches `LeafCut.cuts` via `alternatives` and `LeafCut.offer` in [Section 6.3.2](../../paper/ordinary-rh.pdf#page=111).

| Quantity | Observation |
|---|---:|
| Project modules built with one Lean thread per worker | 1,720 |
| Maximum concurrent compilers | 5 |
| Wall time including the interruption and long gaps between compiler events | 2 h 31 min 56 s |
| Resumed build, including the 994 receipt checks | 6 min 48 s |
| Verification with existing receipts, including both kernel replays | 3 min 42 s |
| Largest individual compiler footprint | 0.61 GiB |
| Largest simultaneous compiler footprint | 2.29 GiB |
| Largest sampled sum of compiler resident set sizes | 14.48 GiB |
| Largest physical footprint of a subsequent Lean check | 1.04 GiB |

The [module measurements](build.tsv) and [check measurements](checks.tsv) cover the successful compilations and the final verification run. Start times are wall-clock offsets from the first version check, including long gaps. Worker durations are measured by the monitor. The interrupted run is unsuitable for a benchmark. The compiler pool excludes concurrent experiments and the separate export checkers. Shared mappings may be counted more than once in resident memory. These measurements exclude library compilation. Compiler times overlap. The two entries for `Replay.lean` refer to the theorem alone and to all registered roots, in that order.

## Results

- [The exact statement](target.log) gives the type and axioms. The kernel replay checks [the final theorem](replay-integer.log) and [all 48 roots](replay-union.log), including the final theorem. The [declaration inventory](live.log) and the [index](../declarations.tsv) count project declarations separately from library dependencies.
- [Manuscript](manuscript.log) and [PrimeCoefficient](prime-coefficient.log) give further checked statements. [Runtime](runtime.log) traces 64 programs with 5,523 reachable compiled names and 42 listed externals.
- [Computed examples](examples.log), [crossings](crossing-example.log), [column identities](columns.log) and [independent expansion](column-tests.log) check specified finite cases. The assertions in [BitFee.lean](../../tools/Verification/BitFee.lean) are silent on success.
- The [paper log](../../paper/checks.log) records the separate checks of numerical examples, dependencies, section and figure links, Lean references, and reproduction of the PDF.

The arithmetic theorem holds for all admissible inputs. These measurements do not estimate the time required to run the arithmetic algorithm on inputs at the scales in the theorem.
