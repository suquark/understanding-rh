-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Digits.Residues.Access.DemandBasis
import all RH.Geometry.Reflection.Probes.Extraction
import RH.Coefficients.Bose.Split
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor
open Finset Graded Panel Bose
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v₀ : AbsoluteValue K ℝ} (P : Family G v₀ (id : Plane → Plane))
  (hv : IsNonarchimedean v₀)

variable {k L X : Type} [Field k] [Finite k] [Finite L] [Finite X]
include hv in
lemma local_copy (φ : k →+* K) (small : ∀ x, v₀ (φ x) ≤ 1) (T : Bose k L X)
    {t : ℝ} (ht : 0 < t)
    (z : L → k) (S : Finset k) (hS : ∀ l, z l ∈ S) (v : Plane) {A : ℝ} (hA : 0 ≤ A) :
    P.bose φ t (T.setLabel (T.label ⊔ View.copy v z)) ≤
      P.bose φ t (T.addTap ⟨v, -A⟩ (Signal.C z)) +
        value G (A * (S.card - 1 : ℕ) / t) := by
  let pressure (U : Bose K L X) := P.graded (U.graded t)
  change pressure ((T.setLabel (T.label ⊔ View.copy v z)).map φ) ≤
    pressure ((T.addTap ⟨v, -A⟩ (Signal.C z)).map φ) + _
  rw [map_addTap, Signal.map_C]
  let r : Deg X (T.I ⊕ Unit) ≃+ Deg X T.I × ℕ := splitTap
  refine P.local_extract hv φ small _ _ z S hS v r rfl ?_ ?_ ?_
  · intro s _ _ h
    exact ⟨⟨h.1, fun i => h.2 (.inl i)⟩, h.2 (.inr ())⟩
  · intro l d
    obtain ⟨⟨e, n⟩, rfl⟩ := r.symm.surjective d
    rw [r.apply_symm_apply]
    exact coeff_addTap_C (T.map φ) _ _ _ _ e n
  · intro d
    obtain ⟨⟨e, n⟩, rfl⟩ := r.symm.surjective d
    rw [r.apply_symm_apply]
    intro hn
    change (T.map φ).score t e ≤
      ((T.map φ).addTap ⟨v, -A⟩ (Signal.C (φ ∘ z))).score t
        (splitTap.symm (e, n)) + _
    erw [score_addTap, add_assoc, le_add_iff_nonneg_right]
    change 0 ≤ n * -A / t + _
    rw [mul_neg, neg_div, add_comm, ← sub_eq_add_neg, sub_nonneg, mul_comm (n : ℝ)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_sub_one_of_lt hn)) hA) ht.le

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
