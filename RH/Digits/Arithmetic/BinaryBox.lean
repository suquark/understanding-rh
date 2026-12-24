import RH.Digits.Parameters.BinaryCompute
import RH.Digits.Parameters.BinaryBoundParams
import RH.Digits.Parameters.UniformPrice

/-! The only size estimate used after forming the signed sums concerns
z divided by 2^j. Use the same fraction of the available exponent at every position. -/

namespace UniformDigits.BinaryBox
open Finset OneParameters BinaryCompute BinaryBound
noncomputable section

variable (v : Input)

def bound : ℝ := (v.B : ℝ) ^ 762 * pairBound v

private theorem bound_eq : bound v = (v.B : ℝ) ^ 100000762 * 2 ^ (v.u / 16) := by
  rw [bound, pairBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, ← mul_assoc, ← pow_add]

theorem B_min : (16 : ℝ) ≤ v.B := by exact_mod_cast v.precision_min
theorem B_one : (1 : ℝ) ≤ v.B := le_trans (by norm_num) (B_min v)
theorem u_real : (v.u : ℝ) = UniformPrice.u v.N v.P v.j := by
  have hj : v.j < v.N := v.stop
  rw [Input.u, Nat.cast_add, Nat.cast_add, Nat.cast_sub hj.le, Nat.cast_one]
  rfl

/-- The large fixed P₀ only needs to dominate 2^128 in this calculation.
The elementary inequality log x ≤ 2√x suffices on that whole range. -/
private theorem log_segment {x : ℝ} (hx : 2 ^ 128 ≤ x) :
    100000762 * Real.log (x ^ 40) ≤ x / 16 := by
  have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hs : 130000000000 ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    exact le_trans (by norm_num) hx
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx')
  have he : Real.log x = 2 * Real.log (Real.sqrt x) := by
    simpa only [Real.sq_sqrt hx'.le, Nat.cast_ofNat] using Real.log_pow (Real.sqrt x) 2
  have hm := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)
  rw [← sq, Real.sq_sqrt hx'.le] at hm
  rw [Real.log_pow]
  norm_num
  linarith only [hm, he, h, hs]

theorem height_log (hP : 2 ^ 128 ≤ v.P) {x : ℝ} (hx : |x| ≤ bound v) :
    Real.log (max 1 |x|) ≤ UniformPrice.u v.N v.P v.j / 4 := by
  rw [bound_eq] at hx
  have h1 : 1 ≤ (v.B : ℝ) ^ 100000762 * 2 ^ (v.u / 16) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (B_one v)) (one_le_pow₀ (by norm_num))
  refine (Real.log_le_log (zero_lt_one.trans_le (le_max_left ..)) (max_le h1 hx)).trans ?_
  have hu : 2 ^ 128 ≤ v.u := by unfold Input.u; omega
  have hlog := log_segment (x := (v.u : ℝ)) (by exact_mod_cast hu)
  rw [← show (v.B : ℝ) = (v.u : ℝ) ^ 40 by rw [Input.B, Nat.cast_pow]] at hlog
  have hpos : 0 < (v.B : ℝ) := zero_lt_one.trans_le (B_one v)
  have h₂ : (16 : ℝ) * (v.u / 16 : ℕ) ≤ v.u := by exact_mod_cast Nat.mul_div_le v.u 16
  have h₃ := mul_le_mul_of_nonneg_left
    (show Real.log 2 ≤ 1 from UniformPrice.c_bounds.2.le)
    (Nat.cast_nonneg (α := ℝ) ((v.u / 16)))
  rw [← u_real, Real.log_mul (pow_pos hpos _).ne' (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne',
    Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hlog, h₂, h₃, Nat.cast_nonneg (α := ℝ) v.u]

end
end UniformDigits.BinaryBox
