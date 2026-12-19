module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Program.FusionLocal
public import RH.Prices.Rules.Reveal
public import RH.Tensor.Layout.Geometry
public import RH.Tensor.Layout.Defs
public import RH.Tensor.Cost.Sums

/-! A common label on two old positions can be copied to a third.
Only an upper bound for ordinary labels on the triangle and a lower
bound on the old wire are needed. This works for nontrivial valuations. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor Flat Flat.Cap
open scoped Classical

variable {s t : Finset Plane}

/-- Once the segment [-z,z] is present, each x can add at most the
increment of the triangle based on this segment. -/
private lemma smaller_increment (x : Plane) (hs : s.Nonempty) (hst : s ⊆ t) :
    width (insert x t) - width t ≤ width (insert x s) - width s := by
  have ht := hs.mono hst
  refine ((planar _).sub (planar _)).compare ((planar _).sub (planar _)) fun g => ?_
  have h : support s g ≤ support t g := by
    rw [support,dite_eq_left hs]
    exact Finset.sup'_le _ _ (fun i hi => le_support (hst hi) g)
  simp only [ins hs, ins ht]
  grind

private lemma triangle_excess (z x : Plane) :
    2*‖z‖ * (width {x,-z,z} - width {-z,z}) ≤ ‖x‖^2 := by
  rw [Cap.width_triangle,width_pair,perim3,dist_comm z x,dist_eq_norm,
    dist_eq_norm,dist_eq_norm, sub_neg_eq_add, ← neg_add', norm_neg,
    show z + z = (2:ℝ) • z by simp [two_smul], norm_smul, Real.norm_of_nonneg (by norm_num)]
  nlinarith only [norm_add_sq_real x z,norm_sub_sq_real x z,
    sq_nonneg (‖x+z‖-‖z‖),sq_nonneg (‖x-z‖-‖z‖)]

private lemma finite_excess (s : Finset Plane) (z : Plane) :
    2*‖z‖ * (width (insert (-z) (insert z s)) - dist (-z) z) ≤ ∑ x ∈ s, ‖x‖^2 := by
  induction s using Finset.induction_on with
  | empty => simp [width_pair]
  | @insert x s hx ih =>
    have h : ({-z,z} : Finset Plane) ⊆ insert (-z) (insert z s) := by
      simp
    have he := smaller_increment x (by simp) h
    rw [Finset.sum_insert hx, Finset.insert_comm z x, Finset.insert_comm (-z) x]
    linear_combination ih + triangle_excess z x + 2*‖z‖ * he

/-- An explicit radius replacing the dominated convergence argument. -/
private lemma two_ends (F : Subfield ℝ) (hs : s.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ z : Plane, Located F z ∧ (∀ x ∈ s, ‖x‖ < ‖z‖) ∧
      width (insert (-z) (insert z s)) ≤ dist (-z) z + ε := by
  let R := max (s.sup' hs norm) ((∑ x ∈ s, ‖x‖^2)/(2*ε))
  let n := ⌈R⌉₊ + 1
  let z : Plane := PiLp.single 2 0 (n:ℝ)
  have hz : ‖z‖ = n := by
    unfold z
    rw [PiLp.norm_single,Real.norm_of_nonneg (by positivity)]
  have large : R < ‖z‖ := by
    rw [hz]
    exact (Nat.le_ceil R).trans_lt (by unfold n; push_cast; exact lt_add_one _)
  have hr := (le_max_right (s.sup' hs norm) ((∑ x ∈ s, ‖x‖^2)/(2*ε))).trans_lt large
  refine ⟨z,?_,fun x hx => ((Finset.le_sup' norm hx).trans (le_max_left ..)).trans_lt large, ?_⟩
  · intro i
    unfold z
    rw [PiLp.single_apply]
    split
    · exact natCast_mem F n
    · exact F.zero_mem
  have hp : 0 < ‖z‖ := by rw [hz]; exact Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [← sub_le_iff_le_add']
  have hr' := (div_lt_iff₀ (mul_pos two_pos he)).mp hr
  rw [← mul_assoc,mul_comm ‖z‖ 2] at hr'
  exact (mul_le_mul_iff_right₀ (mul_pos two_pos hp)).mp ((finite_excess s z).trans hr'.le)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
