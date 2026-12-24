import RH.Digits.Assembly.WholeUpper

/-! The signed quotient uses N - (m+a) bits from the first share,
priced at half length, and at most P+2 more bits from the origin. -/
namespace UniformDigits.Whole
open BinaryCompute (Params)
open UniformPrice (c)

/-- The stronger numerical allowance of the manuscript, before dropping 20nP. -/
theorem upper_reserve_paper (v : Params) (n : ℕ) :
    n * (((v.N-(v.m+v.a):ℕ):ℝ)*c/2 + ((v.P:ℝ)+2)*c)
      + n * v.a * c * (15/32) + 20*n*v.P + 16*n ≤
    ((v.N-v.m:ℕ):ℝ)*(n*c/2) - n := by
  have hc : 2 / 3 < c := by
    unfold c
    rw [Real.lt_log_iff_exp_lt (by norm_num), show (2:ℝ)/3 = ((10:ℕ):ℝ)*(1/15) by norm_num,
      Real.exp_nat_mul]
    have z : Real.exp (1/15) ≤ 15/14 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le z 10) (by norm_num)
  have hP : (64:ℝ) ≤ v.P := by exact_mod_cast v.precision
  have paid : 20*(v.P:ℝ)+17 ≤ (31*v.P-2)*c := by
    linarith only [hP,mul_le_mul_of_nonneg_left hc.le
      (show (0:ℝ) ≤ 31*v.P-2 by linarith only [hP])]
  have h : v.m+v.a ≤ v.N := by have := v.budget; omega
  rw [Nat.cast_sub h, Nat.cast_sub (show v.m ≤ v.N by omega), Nat.cast_add]
  have ha : (v.a:ℝ) = 1024*v.P := by unfold OneParameters.Input.a; push_cast; rfl
  rw [ha]
  linarith only [mul_le_mul_of_nonneg_left paid (Nat.cast_nonneg (α:=ℝ) n)]

end UniformDigits.Whole
