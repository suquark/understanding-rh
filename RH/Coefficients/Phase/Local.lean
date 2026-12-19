module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Rules.Defs
public import RH.Coefficients.Bose.Signal
public import RH.Coefficients.Bose.Weight
public import RH.Coefficients.Phase.Data
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Local comparison

Pricings and phase weights in the local argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open OAI.NumberTheory.Transcendence.Tensor

variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}

/-- The sum of the scalar and angular allowances uses this unit. -/
def unitCost (D : LocalData R K p) (t : ℝ) : ℝ := D.c / Real.sqrt t

/-- A uniform change in the mask intercepts after the inverse exchange. -/
def edge (D : LocalData R K p) (t : ℝ) : ℝ := min 1 (D.unitCost t) / 4

/-- The local factor of a signal with zero constant term. -/
def atom [CharZero K] (D : LocalData R K p) (q : Bool) (x : Signal R L X) :
    BoseWeight K L X :=
  fun l => PowerSeries.subst (↑(Signal.map D.φ x l) : MvPowerSeries X K) (D.basis q)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
