import RH.Digits.Tables.BinaryComputeTable
import RH.Digits.Depth.BinaryConvex
import RH.Digits.Comparison.BinaryInitialWire
import RH.Digits.Parameters.BinaryChoiceScale
import RH.Geometry.Width.Axis

/-! The original word is stored on a vertical segment, and the
permutation on a triangle. Only the upper endpoint is needed here. -/
namespace UniformDigits.BinaryConvex
open BinaryCompute (Params controllerHeight height_high)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Reflection.Mirror (tip)
open scoped Classical RealInnerProductSpace
noncomputable section
variable (v : Params)

def ySites : Finset Plane := BinaryInitial.wordSites (controllerHeight v)
def permSites : Finset Plane := BinaryInitial.controller (controllerHeight v)

theorem tip_scale (x : ℝ) : x • tip = !₂[0,x] := by
  ext i
  fin_cases i <;> simp [tip]

theorem y_high (P : Plane) : (v.B:ℝ)^5000 * P 1 ≤ (Cell.hull (ySites v)).support P := by
  rcases le_total (P 1) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans
      ((Cell.hull (ySites v)).support_nonneg_apply P)
  have a : !₂[0,controllerHeight v] ∈ ySites v := by
    rw [ySites,BinaryInitial.wordSites,tip_scale]
    simp
  have l := (Cell.hull (ySites v)).inner_le_support (Cell.mem_hull a) P
  rw [plane_inner] at l
  change 0*P 0 + controllerHeight v*P 1 ≤ _ at l
  rw [zero_mul,zero_add] at l
  exact (mul_le_mul_of_nonneg_right (height_high v) h).trans l

end
end UniformDigits.BinaryConvex
