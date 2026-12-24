import RH.Digits.Correction.PositiveRead

/-! The holding segments of the two parts of a split. -/

namespace UniformDigits.OneRead

noncomputable section

variable {q : ℤ}

def gap (q : ℤ) (ρ : ℝ) (r : ℕ) : ℝ :=
  (1 - 2 * ρ) / (r * (q - 1))

variable {r m : ℕ} {ρ : ℝ}

theorem gap_pos (hq : 2 ≤ q) (hρ : ρ ≤ 1 / 4) (hr : 0 < r) :
    0 < gap q ρ r := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact div_pos (by linarith) (mul_pos (Nat.cast_pos.mpr hr) (by linarith))

/-- Even with the coefficient three the segment is bounded by the
same 16qm factor. The row geometry gives 8ρ < 1. -/
theorem segment_bound (hq : 2 ≤ q) (hρ : ρ ≤ 1 / 8) (hr : r ≤ 4 * m) :
    3 / gap q ρ r ≤ 16 * q * (m : ℝ) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hr' : (r : ℝ) ≤ 4 * m := by exact_mod_cast hr
  rw [gap, div_div_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 - 2 * ρ)]
  calc
    _ ≤ 3 * (4 * m * (q - 1 : ℝ)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr' (by linarith)) (by norm_num)
    _ ≤ 16 * q * (m : ℝ) * (3 / 4) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hm)

end
end UniformDigits.OneRead
