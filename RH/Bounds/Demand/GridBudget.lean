module
public import RH.Bounds.Reading.Extension
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The denominator only needs to grow with the number of bits in the
table length. The same accuracy applies to a plain or a translated grid. -/
@[expose] public section
namespace Certified.Watch.MeshBudget
open Real

def depth (m d : ℕ) := (d+1)*Nat.clog 2 m

theorem log_bound (m : ℕ) : log m ≤ Nat.clog 2 m := by
  rcases Nat.eq_zero_or_pos m with e|p
  · simp [e]
  have cmp : (m:ℝ) ≤ 2^Nat.clog 2 m := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
  refine (log_le_log (by positivity) cmp).trans ?_
  rw [log_pow]
  exact mul_le_of_le_one_right (by positivity)
    (by linarith only [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))])

theorem cost {n m d : ℕ} (enough : depth m d ≤ n) : ε n * log m ≤ ε d := by
  have h : ((d:ℝ)+1) * Nat.clog 2 m ≤ n := by exact_mod_cast enough
  rw [ε,ε,one_div,inv_mul_le_iff₀ (by positivity),mul_one_div,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left (log_bound m) (by positivity)).trans
    (h.trans (le_add_of_nonneg_right zero_le_one))

end Certified.Watch.MeshBudget
end
