module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Coeff
public import RH.Coefficients.Sectors.Law
public import RH.Prices.Views.Pure

/-!
# From sector operations to Bose pressure comparisons

We give some variants of the sector kernel lemma used to prove the Bose laws.
For coefficient calculations it helps to work over the pricing field after
sending each signal to a series.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R K L X Y : Type} [CommRing R] [Field K]

/-! ## Coefficient formulas -/

section

variable (T : Bose R L X) (t : ℝ) (w : BoseWeight K L X)

/-- Degree leg placement. Independent of prices etc. -/
def seat [Finite X] : View OAI.NumberTheory.Transcendence.Tensor.Plane (Deg X T.I) :=
  (T.graded 0 1).degreeView

lemma seat_rel [Finite X] (s : OAI.NumberTheory.Transcendence.Tensor.Plane) (d e : Deg X T.I) :
    T.seat.rel s d e ↔
      (∀ x, s = (T.row x).site → d.1 x = e.1 x) ∧
      (∀ i, s = (T.loc i).site → d.2 i = e.2 i) := Iff.rfl

end

/-! ## Kernel comparisons -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
