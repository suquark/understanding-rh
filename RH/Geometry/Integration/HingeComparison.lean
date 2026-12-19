module
public import RH.Geometry.Integration.Budget
public section
open OAI.NumberTheory.ExtendedRiemannHypothesis
namespace ArcCost.Allowance

theorem monotone {A B : List Pair} {t : ℝ} (ht : 0 < t)
    (ha : ∀ p ∈ A, p.b < 0) (hb : ∀ p ∈ B, p.b < 0)
    (h : hinges A ≤ hinges B) : quoteList t A ≤ quoteList t B :=
  sub_nonpos.mp (zero.paid (fun _ => le_rfl) ht ha hb fun x => sub_nonpos.mpr (h x))

end ArcCost.Allowance
end
