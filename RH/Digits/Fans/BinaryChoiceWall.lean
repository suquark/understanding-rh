import RH.Digits.Fans.BinaryChoicePass
import RH.Digits.Depth.BinaryDepthFan

/-! Give every omitted packet a copy at the horizontal site. In units
of the mask scale γ this supplies ten times the horizontal projection,
since 10γ ≤ 1. Only selected packets can be light on the strip. -/

namespace UniformDigits.BinaryChoice
open BinaryCompute BinarySquare
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell PL axis axis_inner)
open scoped Classical RealInnerProductSpace
noncomputable section
set_option maxRecDepth 4000

variable (v : Params) (S : Finset Plane) {i j : Rank v} {p : Point}

def effective (i : Rank v) : Cell :=
  if omitted v i then cell v S i ⊔ Cell.seg ((10:ℝ) • axis) else cell v S i

theorem active (h : (effective v S i).support (vec p) < 5) (hs : 1/2 < p.1) :
    ¬omitted v i := by
  intro ho
  rw [effective,ite_eq_left ho,Cell.support_sup,PL.sup_apply,Cell.support_seg,
    real_inner_smul_left,axis_inner] at h
  have low := (le_max_left ..).trans_lt ((le_max_right ..).trans_lt h)
  change 10*p.1 < 5 at low
  linarith only [hs,low]

theorem light (h : (effective v S i).support (vec p) < 5) :
    (cell v S i).support (vec p) < 5 := by
  refine lt_of_le_of_lt (Cell.support_mono ?_ _) h
  unfold effective
  split
  · exact le_sup_left
  · exact le_rfl

private theorem heavy : 16 ≤ (layout v).layout.H :=
  (layout v).large.trans (le_self_pow₀ (layout v).layout.B_one (by decide : (5000:ℕ) ≠ 0))

theorem inside_high (h : (effective v S i).support (vec p) < 5) (hs : 1/2 < p.1) :
    region v i p := by
  by_contra hf
  have e := (external v S i p hf).trans_lt (light v S h)
  have h1 : p.1 ≤ ‖vec p‖ :=
    (le_abs_self _).trans ((le_max_left _ _).trans (radius_le_norm p))
  have hg := (heavy v).trans (layout v).layout.H_le_Z
  linarith only [e, h1, hs, mul_le_mul_of_nonneg_right hg (norm_nonneg (vec p))]

theorem wall_low (b : Bool) (S : Finset Plane)
    (h : (effective v S i).support (vec p) < 5) (hs : 1/2 < p.1) (hl : ¬high v b i) :
    p.2 < -(grid v).g*p.1 := by
  have a := low_of_not_high v b (active v S h hs) hl
  have e := (side (nx_le v.B (B_pos v)) (inside_high v S h hs) (by linarith only [hs])).1 a.2
  rw [mark_left] at e
  exact e

theorem wall_high (b : Bool) (S : Finset Plane)
    (h : (effective v S i).support (vec p) < 5) (hs : 1/2 < p.1) (hh : high v b i) :
    (grid v).g*p.1 < p.2 := by
  have le : nx v.B + 1 ≤ bins v.B := by unfold bins; omega
  have e := (side le (inside_high v S h hs) (by linarith only [hs])).2 hh.1
  rw [mark_right] at e
  exact e

theorem in_bin (h : region v i p) (hm : middle v i) :
    0 < p.1 ∧ (bin v i).mem (p.2/p.1) := by
  have lo := h.1 (i.val-1) (by have := hm.1; omega)
  have hi := h.2 hm.2
  have pos : 0 < p.1 := by
    by_contra! e
    exact (lo.trans hi).not_ge (mul_le_mul_of_nonpos_right (ordered v (Nat.sub_le _ _)) e)
  rw [bin,ite_eq_left hm]
  exact ⟨pos,(le_div_iff₀ pos).mpr lo.le,(div_le_iff₀ pos).mpr hi.le⟩

theorem near (h : (cell v S i).support (vec p) < 5) (hm : ¬ region v i p) :
    |p.1| ≤ (grid v).δ ∧ |p.2| ≤ (grid v).δ := by
  have c := (external v S i p hm).trans h.le
  have hr : ‖vec p‖ ≤ 5/(layout v).layout.H := by
    rw [le_div_iff₀ (layout v).layout.H_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_right (layout v).layout.H_le_Z (norm_nonneg _)).trans c
  exact max_le_iff.mp ((radius_le_norm p).trans hr)

theorem depth_wall :
    BinaryDepth.Wall (grid v) (bin v) (effective v S) where
  separate p i j ne hs := by
    apply le_of_not_gt
    intro bad
    obtain ⟨h,h'⟩ := max_lt_iff.mp bad
    exact ne (exclusive (inside_high v S h hs) (inside_high v S h' hs))
  grid i p h hs := (valid v i).mpr (active v S h hs)
  cone i hi p h := by
    by_cases e : region v i p
    · exact .inl (in_bin v e (kept_middle v ((valid v i).mp hi)))
    · exact .inr (near v S (light v S h) e)

end
end UniformDigits.BinaryChoice
