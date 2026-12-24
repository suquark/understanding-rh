import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace UniformDigits.Paired

noncomputable section Segments

/-- The second coordinate uses the two nearest endpoints a < b. -/
def right (a b s r : ℝ) : ℝ := (r - a * s) / (b - a)

structure Bounds (a₀ a b b₁ ε : ℝ) : Prop where
  gap : a < b
  widthA : a - a₀ ≤ ε * (b - a)
  widthB : b₁ - b ≤ ε * (b - a)

theorem calibrate {B a₀ a b b₁ : ℝ} (hp : 0 < B)
    (hd : 2 / B ^ 200 ≤ b - a)
    (hwa : a - a₀ ≤ 1 / B ^ 250) (hwb : b₁ - b ≤ 1 / B ^ 250) :
    Bounds a₀ a b b₁ (1 / B ^ 50) := by
  have hw : 1 / B ^ 250 ≤ 1 / B ^ 50 * (b - a) := by
    calc
      _ = 1 / B ^ 50 * (1 / B ^ 200) := by rw [one_div_mul_one_div, ← pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (by positivity)).trans hd)
        (by positivity)
  exact ⟨sub_pos.mp (lt_of_lt_of_le (by positivity) hd), hwa.trans hw, hwb.trans hw⟩

end Segments

end UniformDigits.Paired
