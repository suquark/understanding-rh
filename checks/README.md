# Verification records

## Scope of the three conclusions

The [main proof](../RH/) was compiled without importing the supplements, worked examples or tests. The dependency tables follow references in types and bodies. The first row ends at the integer criterion, the second adds the deduction about zeros, and the last includes both theorems about rational witnesses. Physical lines count all lines in imported project files, including comments and blank lines. Covered lines count the union of source intervals reported by Lean for reached declarations. Neither measure includes library sources.

| Conclusion | Imported modules | Physical lines | Reached declarations | Covered lines |
|---|---:|---:|---:|---:|
| [Integer criterion](integer-dependencies.tsv) | 1,307 | 129,663 | 18,153 | 86,953 |
| [Ordinary RH](rh-dependencies.tsv) | 1,335 | 132,413 | 18,453 | 89,520 |
| [RH and both witness theorems](joint-dependencies.tsv) | 1,343 | 133,061 | 18,508 | 90,029 |

The [arithmetic export](arithmetic-export.txt) agrees with the full export on all 23,957 shared records, including references and the hashes of types and bodies. The [kernel replay](replay.log) checked 24,121 project entries over the installed libraries. All 47 omitted unsafe or partial entries lie outside the dependencies of the three conclusions. Separate replays were restricted to [ordinary RH](reached-rh.log) and to [all three conclusions](reached-joint.log). The axioms are `propext`, `Classical.choice` and `Quot.sound`. The [export comparison](comparison/README.md) checked the exact target against Mathlib alone. It also includes independent checks of the proof and the library declarations used by the export.

## Source commands

A Lean source command can introduce several declarations. An inductive type, for example, introduces constructors and a recursor even if a proof needs only a subset of these. Conversely, a notation can be essential to reading the source without appearing in a finished proof term.

The [source audit](source-audit.log) found 11,703 commands introducing a declaration used by at least one conclusion. A further 149 commands support elaboration, including 40 for the diagonal tactic. The [support table](support.tsv) gives their locations and uses. Of 5,660 declarations outside the three proof terms, 5,306 lack an independent source position. Subtracting the number of proof dependencies from the number of declarations does not count removable lines. The [verification guide](../docs/verification.md) explains how to trace particular dependencies.

## Build measurements

The [build record](build.json) and [module table](build.tsv) cover a clean build of the 1,343 project modules against [pinned libraries](library.log). Lean 4.34.1 used up to 6 processes with one Lean thread each. The [clean pass](clean-build.log) took 1155.81 seconds from the first module start to the last completion. It used the pinned libraries and no cached project modules. The proof replays and exports ran separately against the same source hashes.

Peak aggregate resident memory was 14.19 GiB and the peak aggregate physical footprint was 2.27 GiB. The guard sampled project compiler processes only. Resident memory can count shared pages more than once.

## Supplementary statements and tests

The [auxiliary inventory](../inventory/auxiliary.tsv) lists the files outside the main proof. Each supplementary replay includes the three main conclusions.

- The [copying replay](copy-replay.log) adds 13 conclusions on free copying, matrix comparisons and adaptive queries in [Appendix C](../paper/map/C.md).
- The [sector replay](sector-replay.log) adds nine results for the search in Appendix B.
- The [example replay](example-replay.log) adds 120 results. They include the [count of disk tables](../Supplement/DiskCount.lean), a [midpoint calculation](../Examples/MidpointDiagram.lean) and the [reconstruction in Appendix D](../Supplement/Recovery/RecoveryFromRH.lean). The reconstruction uses the result about zeros.
- The [counting replay](counting-replay.log) adds eight results. The [four-site checks](four-counts.log) cover the [multiset interpretation](../Supplement/Counting/SquareCounts.lean), [single-length comparison](../Supplement/Counting/Uniform.lean) and [extension to all positive lengths](../Supplement/Counting/SquareRepeat.lean).

The [87 regression inputs](inputs.tsv) include executable arithmetic tests. The [runtime record](runtime.log) follows 134 entry points to 1,346 compiled declarations, including 37 listed externals. The [polynomial audit](PolyAudit.log) checks coefficient and mask identities. The [dependency audit](RootsAudit.log) checks for 29 specified declarations. Additional checks cover [matrix calculations](MatrixAudit.log), [reconstruction](RecoveryAudit.log), the [sector program](TicketAudit.log) and its [examples](TicketExamples.log).

The [PDF audit](audit.log) covers references, destinations and layout. The [manuscript checks](check-all.log) cover 49 scripts. The [index check](paper-scope.log) compares the links to the saved declarations and printed labels. The [paper index](../paper/CORRESPONDENCE.md) explains the mathematical correspondence.
