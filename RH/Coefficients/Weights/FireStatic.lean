module
public import RH.Coefficients.Weights.FireVariable

/-! When the price family already measures Euclidean distances, the
panel-valued quotes specialize to the fixed quoted costs. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Cook
open Bose Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ}
  {R Y I J : Type} [CommRing R] (S : Cook R K G v₀) (hcal : S.P.Calibrated)

include hcal
lemma intrinsic_fixed (d : Pair) :
    S.intrinsic.quote d = value G (wireQuote S.t d) := by
  change reading G (fun u => S.rateAt d u) = _
  unfold PriceDescent.Window.Family.Calibrated at hcal
  simp only [rateAt,hcal,dist_zero_left]
  rfl

lemma amounts_fixed (l : List Pair) :
    S.amounts S.intrinsic l = value G (quoteList S.t l) := by
  induction l with
  | nil => simp
  | cons d l ih => rw [amounts_cons,ih,S.intrinsic_fixed hcal,quoteList_cons,value_add]

variable [Fintype Y] [Finite I] [Finite J]
lemma compare_hinges {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    {b : J → Pair} {B : J → Y → R}
    (ha : Regular r a A) (fa : Full r a A)
    (hb : Regular r b B) (fb : Full r b B)
    {l m : List Pair} (hl : ∀ d ∈ l, d.b < 0) (hm : ∀ d ∈ m, d.b < 0)
    (H : ∀ i p, ∃ j, B j = A i ∧ a i p + hinges l p ≤ b j p + hinges m p) :
    S.cost r a A + value G (Fintype.card Y * quoteList S.t l) ≤
      S.cost r b B + value G (Fintype.card Y * quoteList S.t m) := by
  simpa only [S.amounts_fixed hcal,nsmul_value] using
    S.compare_hinges_by S.intrinsic ha fa hb fb hl hm H

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Cook
end
