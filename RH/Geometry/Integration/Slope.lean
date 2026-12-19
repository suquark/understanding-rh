module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Linarith

@[expose] public section
open Set Filter Real Topology
noncomputable section
namespace SegmentEstimate


variable {a b k : ℝ} {f g : ℝ → ℝ}

/-- Compare the graph to its affine upper bound using right derivatives. -/
theorem upper (hab : a ≤ b)
    (df : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (bound : ∀ x ∈ Ico a b, g x ≤ k) :
    f b - f a ≤ k * (b-a) := by
  let B := fun x => f a + k * (x-a)
  have dB (x : ℝ) : HasDerivAt B k x := by
    simpa only [B, mul_one] using ((((hasDerivAt_id' x).sub_const a).const_mul k).const_add (f a))
  have v := image_le_of_deriv_right_le_deriv_boundary (f:=f) (B:=B)
    (f':=g) (B':=fun _ => k)
    (fun x hx => (df x hx).continuousAt.continuousWithinAt)
    (fun x hx => (df x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
    (by simp [B]) (fun x _ => (dB x).continuousAt.continuousWithinAt)
    (fun x _ => (dB x).hasDerivWithinAt) bound (right_mem_Icc.mpr hab)
  exact (sub_le_iff_le_add'.mpr v)

theorem both (hab : a ≤ b)
    (df : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (bound : ∀ x ∈ Ico a b, |g x| ≤ k) :
    |f b - f a| ≤ k * (b-a) := by
  apply abs_le.mpr
  refine ⟨?_, upper hab df (fun x h => (abs_le.mp (bound x h)).2)⟩
  have q := upper (f:=fun x => -f x) (g:=fun x => -g x) (k:=k)
    hab (fun x h => (df x h).neg) (fun x h => neg_le.mpr (abs_le.mp (bound x h)).1)
  linarith only [q]

/-- Pass to the left endpoint by continuity. There need not be a derivative there. -/
theorem rise (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (df : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (pos : ∀ x ∈ Ioo a b, 0 ≤ g x) : f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | lt
  · exact le_rfl
  have h : Tendsto f (𝓝[>] a) (𝓝 (f a)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT lt]
    exact (hc a (left_mem_Icc.mpr hab)).mono Ioo_subset_Icc_self
  apply le_of_tendsto h
  filter_upwards [Ioo_mem_nhdsGT lt] with u hu
  have t := image_le_of_deriv_right_le_deriv_boundary
    (f:=fun _ => f u) (f':=fun _ => 0) (B:=f) (B':=g)
    (a:=u) (b:=b) continuousOn_const
    (fun x _ => (hasDerivAt_const x (f u)).hasDerivWithinAt)
    le_rfl (hc.mono (Icc_subset_Icc_left hu.1.le))
    (fun x hx => (df x ⟨hu.1.trans_le hx.1, hx.2⟩).hasDerivWithinAt)
    (fun x hx => pos x ⟨hu.1.trans_le hx.1, hx.2⟩)
  exact t (right_mem_Icc.mpr hu.2.le)

/-- The increase in sinh is at least the increase in its argument. -/
theorem sinh_lower {x : ℝ} (h : 0 ≤ x) : x ≤ sinh x := by
  have rc (u : ℝ) : 1 ≤ cosh u := by
    have e := Real.cosh_sq_sub_sinh_sq u
    nlinarith [sq_nonneg (sinh u),cosh_pos u]
  have d (u : ℝ) : HasDerivAt (fun v => sinh v - v) (cosh u - 1) u :=
    (hasDerivAt_sinh u).sub (hasDerivAt_id' u)
  have q := rise (g:=fun u => cosh u - 1) h
    (fun u _ => (d u).continuousAt.continuousWithinAt) (fun u _ => d u)
    (fun u _ => sub_nonneg.mpr (rc u))
  simpa only [sinh_zero, sub_zero, sub_nonneg] using q

theorem sinh_pos {x : ℝ} (h : 0 < x) : 0 < sinh x :=
  h.trans_le (sinh_lower h.le)

end SegmentEstimate
end
