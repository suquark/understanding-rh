import RH.Digits.Fans.BinaryComputeBins
import Mathlib.Tactic.FieldSimp
import RH.Digits.Parameters.BinaryBoundParams

/-! Each of two branches pairs every low slot with every high slot.
The bound for a single pair includes all its row and output splits. -/

noncomputable section
namespace UniformDigits.BinaryBalance
open BinaryCompute OnePolynomial

variable (v : Params)
set_option exponentiation.threshold 6000

/-- One split for each physical row and one for the lower endpoint. -/
theorem extra_le :
    ((r v.m v.h : ℝ)+1)/(v.Qrow:ℝ) ≤ 1/(v.B:ℝ)^5000 := by
  have terms : r v.m v.h + 1 ≤ v.m^2 := by
    rw [sq]
    exact le_trans v.row_bounds.2.1 (Nat.mul_le_mul_right _ ((by decide : 4 ≤ 192).trans
      (BinaryBound.floor_m v)))
  have all : (r v.m v.h + 1) * v.B^5000 ≤ v.Qrow := by
    calc
      _ ≤ v.m^2 * (v.m^100)^5000 :=
        Nat.mul_le_mul terms (Nat.pow_le_pow_left v.precision_upper _)
      _ = v.m^(2+100*5000) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := v.pow_row (by decide : 2+100*5000 ≤ 2000000)
  have hb : 0 < v.B := B_pos v
  have he : 0 < v.Qrow := Nat.pow_pos v.q_pos
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr he) (pow_pos (Nat.cast_pos.mpr hb) _), one_mul]
  exact_mod_cast all

def pairError (v : Params) : ℝ :=
  1/(v.B:ℝ)^5000

def branchError (v : Params) (n : ℕ) : ℝ :=
  2 * n * ((nx v.B * ny v.B : ℕ):ℝ) * pairError v

theorem pair_count (n : ℕ) : branchError v n = n * (2/(v.B:ℝ)^4258) := by
  have hb : (0:ℝ) < v.B := Nat.cast_pos.mpr (B_pos v)
  simp only [branchError, pairError, ny, nx, Nat.cast_mul, Nat.cast_pow]
  field_simp

end UniformDigits.BinaryBalance
