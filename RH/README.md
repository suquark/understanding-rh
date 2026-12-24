# Guide to the Lean proofs

All Lean modules in this directory belong to one project. The [paper](../paper/ordinary-rh.pdf) states the mathematical results. The [section index](../paper/CORRESPONDENCE.md) links the numbered statements to their declarations and explains differences in the arguments.

## Three entry files

1. [RampInteger.lean](RampInteger.lean) proves `RampSingleBand.checked_at` at the explicit threshold and `RampSingleBand.checked` for all sufficiently large scales. The [integer criterion](Primes/Tests/BinaryEndInteger.lean) tests the exceptional set of dilations for every permitted shift vector.
2. [RampWitness.lean](RampWitness.lean) uses this result to verify the [witness algorithm](../docs/construction.md). The statements `Disk.Binary.shifted_prime_bins` and `Disk.Binary.ordinary_prime_bins` cover prescribed shifts and zero shifts, respectively.
3. [RampMainSingle.lean](RampMainSingle.lean) applies `Disk.Binary.rh_of_integer` to `RampSingleBand.checked`. The result `RampSingleBand.from_binary_tables` has type `RiemannHypothesis`. The witness theorems explain the constructive output. The deduction about zeros can use the integer criterion directly.

## Dependency boundaries

The proof files here import no [supplements](../Supplement/), [worked examples](../Examples/) or [regression tests](../Tests/). To see which declarations each conclusion uses, follow the [dependency tables](../checks/README.md) or search for a particular name with [scope.py](../tools/scope.py). The [verification guide](../docs/verification.md#trace-a-dependency) gives an example.

## Following the proof

| Mathematical question | Starting points |
|---|---|
| Which operations can be performed at one site? | [Tensor comparisons](Tensor/), [finite systems](Finite/), [prices](Prices/) |
| How do distances enter the cost of an operation? | [Geometry](Geometry/), [four-site obstruction](../paper/map/15.md) |
| What forces the lower bound on cost? | [Digits](Digits/), [coefficient tables](Coefficients/) |
| How does divisibility imply the upper bound? | [Prime power bounds](Bounds/PrimePowers/), [upper comparison](../paper/map/13.md) |
| Which finite tests imply the estimate? | [Certificates](Certificates/), [prime tests](Primes/Tests/), [witnesses](Primes/Witnesses/) |
| How is a zero excluded? | [Translated prime counts](Analysis/Translations/), [poles and the radius of convergence](Analysis/Poles/) |

Some adapted files retain the `OAI` namespace. The [module manifest](../inventory/sources.json) lists the files in this project. The proof imports its dependencies from this tree and the pinned Lean and Mathlib installations. The [source notes](../docs/sources.md) give the upstream credits.

The [verification guide](../docs/verification.md) explains how to inspect the proof and run the separate examples. The [check records](../checks/README.md) account for imports, reachable declarations and axioms.
