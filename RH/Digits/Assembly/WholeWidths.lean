import RH.Digits.Assembly.WholeBase
import RH.Bounds.PrimePowers.Readout.DenseSite
import RH.Digits.Increments.BinaryPriceGeometry

/-! The upper price pays the two radii separately; the lower price pays
their triangle. Moving an index already at the lower site from yD to xD
costs at most half the distance when 0 ≤ y ≤ x ≤ 1. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

namespace UniformDigits.Whole
open UniformPrice (c)

variable (N : ℕ)

/-- A common length for the two radii. -/
def radius : ℝ := Real.sqrt ((N:ℝ)^2 + 1)

theorem minus_norm : ‖xMinus N‖ = radius N := by
  rw [← Real.sqrt_sq (norm_nonneg _), plane_norm_sq]
  simp [xMinus, radius, add_comm]

theorem plus_norm : ‖xPlus N‖ = radius N := by
  rw [← Real.sqrt_sq (norm_nonneg _), plane_norm_sq]
  simp [xPlus, radius, add_comm]

theorem split_width :
    (Cell.hull {xMinus N, xPlus N}).width = radius N + N := by
  have h : ‖xMinus N - xPlus N‖ = 2 * (N:ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), plane_norm_sq]
    have z : (xMinus N - xPlus N) 1 = -(2 * (N:ℝ)) := by
      simp [xMinus, xPlus]
      ring
    rw [z, neg_sq]
    simp [xMinus, xPlus, Real.sqrt_sq (show (0:ℝ) ≤ 2 * N by positivity)]
  rw [Cell.width_hull, Flat.Cap.width_triangle, perim3,
    dist_zero_left, dist_zero_right, dist_eq_norm, h, minus_norm, plus_norm]
  ring

def addedWidth (x : ℝ) :=
  (x + Real.sqrt ((N:ℝ)^2 + (1-x)^2) - radius N) / 2

theorem width_to_axis {x : ℝ} (hx : 0 ≤ x) :
    (Cell.hull {xMinus N, x • axis}).width - (Cell.seg (xMinus N)).width = addedWidth N x := by
  have h : ‖xMinus N - x • axis‖ = Real.sqrt ((N:ℝ)^2 + (1-x)^2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), plane_norm_sq]
    simp [xMinus, add_comm]
  rw [Cell.width_seg, Cell.width_hull, Flat.Cap.width_triangle, perim3, dist_zero_left,
    dist_zero_right, dist_eq_norm, h, minus_norm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hx, norm_axis]
  unfold addedWidth
  ring

theorem width_difference {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) :
    (Cell.hull {xMinus N, x • axis}).width - (Cell.hull {xMinus N, y • axis}).width
      ≤ (x-y)/2 := by
  have a := width_to_axis N (hy.trans hyx)
  have b := width_to_axis N hy
  have h := Real.sqrt_le_sqrt (add_le_add_right
    (pow_le_pow_left₀ (sub_nonneg.mpr hx) (show 1-x ≤ 1-y by linarith) 2) ((N:ℝ)^2))
  unfold addedWidth at a b
  linarith only [a,b,h]

theorem complete_width :
    (Cell.hull {xMinus N, axis}).width - (Cell.hull {xMinus N, outputSite}).width
      ≤ 15/32 := by
  have h := width_difference N (x:=1) (y:=1/16) (by norm_num) (by norm_num) le_rfl
  rw [one_smul, show ((1:ℝ)-1/16)/2=15/32 by norm_num] at h
  exact h

theorem final_seg : Cell.seg outputSite ≤ Cell.seg axis := by
  simpa only [outputSite, one_smul] using
    BinaryPrice.nested (a:=1/16) (b:=1) (by norm_num) (by norm_num)

theorem complete_width_sup :
    (Cell.hull {xMinus N, outputSite} ⊔ Cell.seg axis).width -
      (Cell.hull {xMinus N, outputSite}).width ≤ 15/32 := by
  have h := complete_width N
  simp only [Cell.hull_insert, Cell.hull_singleton, sup_assoc, sup_eq_right.mpr final_seg] at h ⊢
  exact h

theorem quotient_width :
    (Cell.seg (xMinus N) ⊔ Cell.seg axis).width - (Cell.seg (xMinus N)).width ≤ 1/2 := by
  have h := width_difference N (x:=1) (y:=0) le_rfl zero_le_one le_rfl
  simpa only [one_smul, zero_smul, Cell.hull_insert, Cell.hull_singleton, Cell.seg_zero,
    sup_eq_left.mpr (Cell.zero_le _), sub_zero] using h

end UniformDigits.Whole
