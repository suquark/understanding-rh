module
public import RH.Prices.Places.Slopes.OffsetTight
public import RH.Bounds.PrimePowers.High.Tents
import all RH.Bounds.PrimePowers.High.Tents
import all RH.Bounds.PrimePowers.Low.Near
import Mathlib.Tactic.Linarith

/-! At both ends of the high sensor window the available room
exceeds the actual loss allowance used by field_tags. -/
@[expose] public noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain High
open Real
namespace ExactPrice.Offset.SlopeStep

variable (r : Radius) (b : High.Batch)

lemma left_gap : 4 * b.left r ≤ 4 / r.outer * (b.scale - b.left r) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp r.outer) (b.left_pos r).le
  have eq : b.left r * Real.exp r.outer = b.scale := by
    rw [Batch.left,← Real.exp_add,sub_add_cancel,Batch.scale]
  rw [eq] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ r.outer_pos]
  linarith only [h]

lemma right_gap : 4 * b.scale ≤ 4 / r.outer * (b.right r - b.scale) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp r.outer) b.scale_pos.le
  have eq : b.scale * Real.exp r.outer = b.right r := by
    rw [Batch.scale,← Real.exp_add,Batch.right]
  rw [eq] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ r.outer_pos]
  linarith only [h]

lemma left_room : b.left r / 200 ≤ -(shape r b).f (b.left r) := by
  rw [High.shape,Tent.f_near,High.steep]
  have hy := mul_le_mul_of_nonneg_right b.stage.depth_bounds.2 (b.left_pos r).le
  linarith only [hy,left_gap r b,b.left_pos r]

lemma right_room : b.left r / 200 ≤ -(shape r b).g (b.right r) := by
  rw [High.shape,Tent.g_near,High.steep]
  have hy := mul_le_mul_of_nonneg_right b.stage.depth_bounds.2
    (b.scale_pos.trans (b.scale_lt_right r)).le
  linarith only [hy,right_gap r b,b.right_le r,b.left_lt_scale r,b.scale_pos]

lemma tail_room : 1 ≤ tail (shape r b) := by
  apply Finset.le_inf'
  rintro (_|i) _
  · change 1 ≤ -(b.stage.depth - 4 / r.outer)
    have h : 2 ≤ 4 / r.outer :=
      (le_div_iff₀ r.outer_pos).mpr (by linarith only [r.outer_small])
    linarith only [h,b.stage.depth_bounds.2]
  · exact Empty.elim i

end ExactPrice.Offset.SlopeStep
end
