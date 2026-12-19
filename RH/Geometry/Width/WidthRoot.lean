module
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Positivity

/-! A lower approximation to a square root with error at most 1/m. -/
@[expose] public section
namespace RationalWidth

def rootDown (u : ℚ) (m : ℕ) : ℚ := (Nat.sqrt ⌊u * (m:ℚ)^2⌋₊ : ℚ) / (m:ℚ)

theorem root_error (u : ℚ) (hu : 0 ≤ u) {m : ℕ} (hm : 0 < m) :
    (rootDown u m : ℝ) ≤ Real.sqrt u ∧
    Real.sqrt u ≤ (rootDown u m : ℝ) + 1/(m:ℝ) := by
  let n := ⌊u * (m:ℚ)^2⌋₊
  let k := Nat.sqrt n
  have lower : (k:ℚ)^2 ≤ u * (m:ℚ)^2 := by
    have low : k^2 ≤ n := by simpa only [sq] using Nat.sqrt_le n
    exact (Nat.cast_le.mpr low).trans (Nat.floor_le (by positivity))
  have upper : u*(m:ℚ)^2 ≤ ((k:ℚ)+1)^2 := by
    have hi : n+1 ≤ (k+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt n
    refine (Nat.lt_floor_add_one _).le.trans ?_
    exact_mod_cast hi
  have lo : (k:ℝ)^2 ≤ (u:ℝ)*(m:ℝ)^2 := by exact_mod_cast lower
  have hi : (u:ℝ)*(m:ℝ)^2 ≤ ((k:ℝ)+1)^2 := by exact_mod_cast upper
  change ((k:ℚ)/(m:ℚ):ℚ) ≤ (Real.sqrt u:ℝ) ∧
    (Real.sqrt u:ℝ) ≤ (((k:ℚ)/(m:ℚ):ℚ):ℝ) + 1/(m:ℝ)
  push_cast
  rw [←add_div,div_le_iff₀ (by positivity : (0:ℝ) < m),le_div_iff₀ (by positivity : (0:ℝ) < m)]
  constructor
  · rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by exact_mod_cast hu)]
    exact lo
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by exact_mod_cast hu)]
  exact hi

end RationalWidth
