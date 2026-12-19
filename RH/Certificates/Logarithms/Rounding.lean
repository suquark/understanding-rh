module
public import RH.Certificates.Logarithms.AlgebraicLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The logarithm of the positive rational power 2^(1/(d+1))
provides a strictly positive allowance no larger than 1/(d+1). -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Grid
open ExactPrice

def rounding (d : ℕ) : Amount := (Amount.ofNat 2).scale (1/((d:ℚ)+1))

theorem rounding_spec (d : ℕ) : 0 < (rounding d).val ∧
    (rounding d).val ≤ 1 / ((d:ℝ)+1) := by
  have h : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  simp only [rounding,Amount.val_scale,Amount.val_nat]
  push_cast
  exact ⟨mul_pos (by positivity) (Real.log_pos (by norm_num)),
    mul_le_of_le_one_right (by positivity) h⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Grid
end
