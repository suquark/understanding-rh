module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.

public import RH.Prices.Rules.Defs
public import RH.Tensor.Scalars.Defs
public import RH.Tensor.Identities.FusionBox

/-! Archimedean estimate on any finite collection of words. The original
Euclidean to ℓ¹ comparison is from OpenAI Arch/Word.lean. -/
public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Real OAI.NumberTheory.Transcendence Arith

variable {K : Type} [Field K]

namespace Activation.Arch

/-- A finite bound per letter gives the same cost per copy on every sector.
The set of letters may be infinite. The only sets used in this bound are the
projections of the given finite table. -/
theorem finite_table {B : Type} (f : B → K) (cost : B → ℝ) (C : ℝ)
    (hs : ∀ (v : InfinitePlace K) (s : Finset B), ∑ b ∈ s, v (f b) * exp (-cost b) ≤ exp C)
    (n : ℕ) {X : Type} [Finite X] (e : X → Fin n → B) (he : Function.Injective e)
    (d : ℝ) (hd : ∀ x, ∑ i, cost (e x i) = d)
    (T : X → K) (hT : ∀ x, T x = ∏ i, f (e x i)) :
    ∀ v : InfinitePlace K, ∑ᶠ x, v (T x) ≤ exp (n * C + d) := by
  let := Fintype.ofFinite X
  intro v
  rw [finsum_eq_sum_of_fintype]
  let F (b : B) := v (f b) * exp (-cost b)
  have nn (b) : 0 ≤ F b := mul_nonneg (v.val.nonneg _) (exp_nonneg _)
  rw [exp_add, ← div_le_iff₀ (exp_pos d), div_eq_mul_inv, ← exp_neg]
  calc
    _ = ∑ x, ∏ i, F (e x i) := by
      simp_rw [F, Finset.prod_mul_distrib, ← map_prod, ← exp_sum, Finset.sum_neg_distrib,
        hd, Finset.sum_mul, hT]
    _ ≤ ∏ _i : Fin n, exp C := box_product (fun _ => F) (fun _ => nn)
        (fun _ => exp C) (fun _ => hs v) he _
    _ = exp (n * C) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, exp_nat_mul]

end Activation.Arch
end OAI.NumberTheory.ExtendedRiemannHypothesis
