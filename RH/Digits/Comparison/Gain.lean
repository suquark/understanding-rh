module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Comparison.LowSignal
public import RH.Primes.Bands.Scale
public import RH.Analysis.Windows.Dirichlet
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Prices.Rules.Defs
public import RH.Prices.Views.Expansion

/-!
# Finite comparison interface

* `Admissible`: as r:admissible with parameters explicit at a single
  scale; see also variations noted in the low and test definitions.
* `gain`: normalized excess price (r:normalized).
* `UnboundedGain`: quantified existence of the geometric construction
  with arbitrarily large gain.
* `GainLowerBound` supplies the lower bound used to deduce the critical line.

These configurations are of twofold interest. On the construction
side of the comparison we want `UnboundedGain` when the digit prime
is sufficiently large. On the arithmetic side we want an eventual
upper bound on `gain` (at fixed size parameter) under the prime
excess assumption. We will use the **same** fixed pair of prices
on both sides.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {E ι : Type} {n : ℕ}

/-- Final output site. -/
def finalSite : Plane := (1 / 100 : ℝ) • axis

/-- `T⁺` as a view. Add low residues, then outputs (combined as a tuple at
the final site). As always we use this as a centered label tensor. -/
def View.withFinal (V : View Plane E) [Finite ι] (lows : ι → Low Q E)
    (y : Fin n → E → 𝓞 K) : View Plane E :=
  V.withLows lows ⊔ View.copy finalSite (fun e i => y i e)

end OAI.NumberTheory.ExtendedRiemannHypothesis
