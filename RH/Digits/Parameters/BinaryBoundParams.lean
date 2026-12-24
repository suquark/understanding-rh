import RH.Digits.Arithmetic.OneCompute
import RH.Digits.Parameters.OneParameters

/-! At position j use at most one sixteenth of the remaining
allowance for the first terminal integer. -/

namespace UniformDigits.BinaryBound
open OneParameters OnePolynomial

variable (v : Input)

theorem floor_m : 192 ≤ v.m := by
  have := v.precision_room
  have := v.precision
  omega

theorem room_m : v.m ^ 2 ≤ v.Qrow := v.pow_row (by decide)

theorem room_B {k : ℕ} (hk : 100*k ≤ 2000000) : v.B ^ k ≤ v.Qrow :=
  (Nat.pow_le_pow_left v.precision_upper k).trans
    ((pow_mul v.m 100 k).symm.le.trans (v.pow_row hk))

theorem floor_row : 192 ≤ v.Qrow :=
  (floor_m v).trans ((le_self_pow₀ v.m_pos (by decide : (2:ℕ) ≠ 0)).trans (room_m v))

theorem Q_range : 1 ≤ v.Q ∧ v.Q ≤ v.m ^ 2 := by
  refine ⟨pow_pos v.q_pos _, ?_⟩
  rw [Input.Q,v.digits,← pow_mul,Nat.mul_comm _ 2]
  exact Nat.pow_le_pow_right v.q_pos (min_le_right ..)

def pairBound : ℕ := v.B^100000000 * 2^(v.u/16)

end UniformDigits.BinaryBound
