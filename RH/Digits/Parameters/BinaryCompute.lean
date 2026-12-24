import RH.Digits.Arithmetic.OneCompute
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm

/-! The input fan and every row use the same precision Qrow. -/
namespace UniformDigits.BinaryCompute

abbrev Params := OneParameters.Input

def strength (v : Params) : ℕ := (v.m * v.B^210)^60

theorem B_pos (v : Params) : 0 < v.B := by
  unfold OneParameters.Input.B OneParameters.Input.u
  exact pow_pos (Nat.succ_pos _) _

theorem strength_pos (v : Params) : 0 < strength v :=
  pow_pos (Nat.mul_pos v.m_pos (pow_pos (B_pos v) _)) _

end UniformDigits.BinaryCompute
