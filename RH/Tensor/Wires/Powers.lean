module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Labels
public import RH.Tensor.Comparison.Mask

/-! # Ordinary restrictions from unrestricted dual tests -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

open Filter
open scoped Pointwise

variable {K F S : Type} [Field K] [Field F]

lemma res_scalar {X : Type} [Finite X] (L : Layout S X) (t : X → K) (c : K) :
    (Raw.of L t).obj.Res (Raw.of L (c • t)).obj := by
  apply Obj.res_obj.mpr
  change L.Res t L (c • t)
  rw [show c • t = t * (fun _ => c) by funext; simp [mul_comm]]
  exact Layout.res_mul _ (L.pure_const _)

namespace PowerComparison

-- Also compare duality argument in Tensor/Dual/Symmetric
lemma span {X I : Type} [Fintype X] [Fintype I] (w : I → X → K) (t : X → K)
    (h : ∀ f : X → K, (∀ i, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    ∃ c : I → K, ∑ i, c i • w i = t := by
  apply (Submodule.mem_span_range_iff_exists_fun K).mp
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  have e (u : X → K) : φ u = ∑ x, φ (Pi.single x 1) * u x := by
    conv_lhs => rw [show u = ∑ x, u x • Pi.single x 1 by ext; simp [Pi.single_apply]]
    simp [mul_comm]
  rw [e]
  refine h _ (fun i => ?_)
  rw [← e]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span (Set.mem_range_self i))

end PowerComparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
