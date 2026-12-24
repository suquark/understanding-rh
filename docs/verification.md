# Verifying the formal proof

Use the root of the repository as your working directory. The Lean proof, the witness program and the examples serve different purposes. The [main statements](../RH/README.md) identify the three entry files. [The measurements](../checks/README.md) distinguish their dependencies.

## Build from the pinned sources

Use Lean 4.34.1, Python 3.10 or newer and a POSIX shell. The [Lake manifest](../lake-manifest.json) and [library source inventory](../inventory/libraries.tsv) identify the nine library checkouts. The Mathlib revision is `d13f23b723b8a846827a245b89c10fc7d3f11612`. No separate copy of the upstream proof is needed.

```sh
lake exe cache get
JOBS=2 sh verify.sh
```

For an existing compiled checkout use the following commands instead.

```sh
export RH_MATHLIB=/absolute/path/to/mathlib
JOBS=2 sh verify.sh
```

Use a fresh working directory if the aim is to compile every project module. The build checks the source and import hashes and can reuse matching receipts on later runs. It writes generated files under `.build/`. Each compiler uses one Lean thread. Reduce `JOBS` on a memory-constrained system. The extra memory guard in [lean_guard.py](../tools/lean_guard.py) is specific to macOS.

By default [verify.sh](../verify.sh) runs the main proof checks followed by the supplements, examples and regression tests. Use `JOBS=2 sh verify.sh main` to check only the integer criterion, ordinary RH and the two witness theorems. This command needs none of the files in `Supplement/`, `Examples/` or `Tests/`.

The main check verifies the source inventories, builds the modules, replays project declarations over the installed libraries and compares the arithmetic export with the full export. The [separate export comparison](../tools/comparison/README.md) checks equality of the statement with Mathlib's definition and replays the exported proof with its library dependencies.

## Trace a dependency

After checking the source digests, [scope.py](../tools/scope.py) searches the recorded dependency tables by declaration name or module. For example, to see where the proof of RH uses the integer criterion, run

```sh
python3 -B tools/scope.py --path '^RampSingleBand[.]checked$'
```

The path starts at `RampSingleBand.from_binary_tables`. It shows one caller chain. There can be others. Without a search pattern the command counts declarations. Use `--root integer`, `--root rh` or `--root joint` to select each of the three tables. The options `--root analysis` and `--root witness` select the increments from the first table to the second and from the second to the third.

The [source check](../tools/check_sources.py) parses commands and matches their locations to the declarations in the dependency tables. It checks the remaining declarations against the [elaboration inventory](../inventory/elaboration.tsv) and follows the local diagonal tactic separately. This catches new unused source declarations even inside a module required elsewhere. It does not decide whether a shorter mathematical proof exists.

## Run a separate suite

After the main build, the [auxiliary runner](../tools/verify_aux.py) builds the prerequisites of the selected suite. Choose `all` for the complete set or run one of the following commands.

```sh
JOBS=2 python3 -B tools/verify_aux.py sector
JOBS=2 python3 -B tools/verify_aux.py examples
JOBS=2 python3 -B tools/verify_aux.py counting
JOBS=2 python3 -B tools/verify_aux.py copy
JOBS=2 python3 -B tools/verify_aux.py tests
```

The [sector search](../Supplement/Sector/) proves the certificate results in [Appendix B](../paper/map/B.md). The examples suite includes the [matrix formulas](../Supplement/Matrix/), the [reconstruction](../Supplement/Recovery/) and [worked examples](../Examples/). The [counting suite](../Supplement/Counting/) covers the multiset interpretation and the extension of the four-site obstruction to all positive lengths. The [copying suite](../Supplement/Copy/) checks [Appendix C](../paper/map/C.md) and uses the [registered conclusions](../inventory/copy-roots.txt). Each supplementary replay includes the three primary conclusions.

The [regression tests](../Tests/) include [polynomial identities](../Tests/PolyAudit.lean) and [required dependencies](../Tests/RootsAudit.lean). Use `python3 -B tools/verify_aux.py intervals` for the [arithmetic tests](../tools/check_intervals.py) alone. They check endpoint conventions, small integer examples and the external calls of the compiled functions.

## Rebuild the manuscript

Use pdfLaTeX, the LaTeX packages listed in [paper.tex](../paper/source/paper.tex), Poppler and the Python package `pypdf`. This check does not invoke Lean.

```sh
sh paper/source/verify.sh
python3 -B paper/check_correspondence.py
```

The first command rebuilds `paper/source/build/paper.pdf`. The second compares the references in the [section guide](../paper/CORRESPONDENCE.md) with the source files, printed labels and saved Lean dependency tables. The tests check the typeset references, diagram data and selected finite calculations. They cannot verify the entire written proof. [Appendix E](../paper/ordinary-rh.pdf#page=177) and the [statement index](../paper/CORRESPONDENCE.md) explain where the formal and written arguments differ.
