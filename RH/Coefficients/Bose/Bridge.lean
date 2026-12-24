module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Coeff
public import RH.Coefficients.Sectors.Law
public import RH.Prices.Views.Pure

/-!
# Local observations of the row and tap degrees

The view `seat` retains the degrees visible at each site.
`seat_rel` expresses this test separately for rows and taps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R K L X Y : Type} [CommRing R] [Field K]



section

variable (T : Bose R L X) (t : ℝ)

/-- Degree leg placement. Independent of prices etc. -/
def seat [Finite X] : View OAI.NumberTheory.Transcendence.Tensor.Plane (Deg X T.I) :=
  (T.graded 0).degreeView

lemma seat_rel [Finite X] (s : OAI.NumberTheory.Transcendence.Tensor.Plane) (d e : Deg X T.I) :
    T.seat.rel s d e ↔
      (∀ x, s = (T.row x).site → d.1 x = e.1 x) ∧
      (∀ i, s = (T.loc i).site → d.2 i = e.2 i) := Iff.rfl

end



end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
