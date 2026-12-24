import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RH.Digits.Parameters.OneParameters

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BinarySensorDepth
open UniformDigits.OneParameters Real

variable (u : Input)

theorem base_lower : (32 : ℝ) ≤ u.b := by
  rw [Input.b, u.binary]
  exact_mod_cast (Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show 5 ≤ u.t from le_trans (by decide) u.depth))

/-- The old rows cost an exponential term each. The reserved number of
bits in b makes that term smaller than the reciprocal of m^34. -/
theorem log_room : (u.m:ℝ)^34 ≤ exp (3*u.b) := by
  have mp : 0 < (u.m:ℝ) := Nat.cast_pos.mpr u.m_pos
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_pow, u.digits,
    Nat.cast_pow, log_pow, u.binary]
  push_cast
  have ht : 34 * (u.J*u.t) ≤ 3 * u.b := by have := u.bit_budget; omega
  have hl : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hl)
    (by norm_num)).trans (by exact_mod_cast ht)

end OAI.NumberTheory.ExtendedRiemannHypothesis.BinarySensorDepth
