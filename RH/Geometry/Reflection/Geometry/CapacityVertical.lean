module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Pages.Pages
public import RH.Tensor.Wires.Basic
public import RH.Tensor.Cost.Labels

/-! # A finite test for separation by one unit -/

noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence Tensor Schanuel
open scoped Topology unitInterval

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

/-- A single finite array suffices. For an interior point i the two neighbours
    have the same horizontal spacing δ. The two probes are lifted by εδ. -/
@[expose] public def basePoint (r δ : ℝ) (i : ℤ) : Plane :=
  !₂[(i:ℝ)*δ,r]

public lemma mesh_bound {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {i : ℤ} (hl : -(n:ℤ) ≤ i) (hu : i ≤ (n:ℤ)) :
    |(basePoint r (r / (n:ℝ)) i) 0| ≤ r := by
  have hab : |(i:ℝ)| ≤ n := by rw [abs_le]; exact_mod_cast And.intro hl hu
  have hδ := div_pos hr (show 0 < (n:ℝ) by positivity)
  simp only [basePoint, Matrix.cons_val_zero, WithLp.ofLp_toLp]
  rw [abs_mul,abs_of_pos hδ]
  exact (mul_le_mul_of_nonneg_right hab hδ.le).trans_eq (mul_div_cancel₀ _ (by positivity))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
