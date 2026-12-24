import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The price per bit and the position scale used to sum the reading costs. -/

namespace UniformPrice

noncomputable section

/-- Natural logarithm of the binary alphabet size. -/
def c : ℝ := Real.log 2

private theorem two_lt_exp_one : 2 < Real.exp 1 := by
  rw [← one_add_one_eq_two]
  exact Real.add_one_lt_exp one_ne_zero

theorem c_bounds : 1 / 2 < c ∧ c < 1 := by
  unfold c
  rw [Real.lt_log_iff_exp_lt (by norm_num), Real.log_lt_iff_lt_exp (by norm_num)]
  constructor
  · exact (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).trans_le
      (by norm_num)
  · exact two_lt_exp_one

/-- P is P₀. The positions in the sum run from m to N − 1. -/
def u (N : ℕ) (P : ℝ) (j : ℕ) : ℝ := (N : ℝ) - j + P + 1

def R (N : ℕ) (P : ℝ) (j : ℕ) := (u N P j) ^ 40

end
end UniformPrice
