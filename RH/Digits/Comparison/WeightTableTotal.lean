import RH.Digits.Comparison.BinaryBalanceBudget
import RH.Digits.Tables.BinaryComputePair
import Mathlib.Tactic.Linarith

/-! The last physical row is included in the row count. The product xy
uses two cuts. The lower cut of the last input adds one more. -/

namespace UniformDigits.Weight.Table
open BinaryCompute

theorem pair_total (v : Params) :
    (degree v : ℝ) * (1 / (v.Qrow:ℝ) / 4) +
      (1 / (v.B:ℝ)^5000 / 4 * 2 + 1 / (v.Qrow:ℝ) / 4) ≤
      BinaryBalance.pairError v := by
  have he := BinaryBalance.extra_le v
  rw [div_eq_mul_one_div] at he
  unfold degree BinaryBalance.pairError
  linarith only [he, show (0:ℝ) ≤ 1/(v.B:ℝ)^5000 by positivity]

end UniformDigits.Weight.Table
