import RH.Digits.Parameters.UniformPrice
import RH.Geometry.Width.Width
import RH.Geometry.Width.Generate
import RH.Geometry.Width.Axis
import RH.Digits.Labels.Cell

/-! The shorter horizontal segment lies inside the segment for the final read. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis

namespace UniformDigits.BinaryPrice

lemma nested {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    Cell.seg (a • axis) ≤ Cell.seg (b • axis) := by
  by_cases h : b = 0
  · rw [show a = b by linarith]
  have hpos : 0 < b := lt_of_le_of_ne (ha.trans hb) (Ne.symm h)
  apply Cell.seg_le.mpr
  have hm : b • axis ∈ Cell.seg (b • axis) := Cell.seg_le.mp le_rfl
  have step := (Cell.seg (b • axis)).convex hm (Cell.zero_mem _) (a := a/b)
    (b := 1-a/b) (by positivity) (sub_nonneg.mpr ((div_le_one hpos).mpr hb)) (by ring)
  simpa only [smul_zero,add_zero,smul_smul,div_mul_cancel₀ a h] using! step

end UniformDigits.BinaryPrice
