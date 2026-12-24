import RH.Digits.Parameters.UniformPrice

/-! Telescope the actual signed columns. No integer coefficient is required
after division by 2^j. -/
namespace UniformDigits.Whole
open UniformPrice Finset

theorem sum_bound {m N P : ℕ} (hm : m ≤ N) (hP : 8 ≤ P)
    (z : ↥(Ico m N) → ℤ)
    (hz : ∀ j, Real.log (max 1 |(z j : ℝ) / 2^j.val|) ≤ u N P j.val / 4) :
    |∑ j, z j| < (2 : ℤ) ^ (N + P - 1) := by
  let f (j : ℕ) := (2 : ℝ)^j * Real.exp (u N P j / 4)
  have step (j : ↥(Ico m N)) : |(z j : ℝ)| ≤ 2*f (j.val+1) - 2*f j.val := by
    have h := (le_max_right (1 : ℝ) |(z j : ℝ) / 2^j.val|).trans
      ((Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left ..))).mp (hz j))
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2^j.val),
      div_le_iff₀ (by positivity), mul_comm] at h
    have hq : Real.exp (1/4) ≤ 4/3 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    have hs : f j.val ≤ 2/3*f (j.val+1) := by
      unfold f
      rw [show u N P j.val / 4 = u N P (j.val+1) / 4 + 1/4 by
        unfold u; push_cast; ring, Real.exp_add, pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left hq
        (by positivity : 0 ≤ (2:ℝ)^j.val * Real.exp (u N P (j.val+1)/4))]
    exact h.trans (by change f j.val ≤ _; linarith only [hs])
  have hs := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum (fun j _ => step j))
  have htel : ∑ j : ↥(Ico m N), (2*f (j.val+1) - 2*f j.val) = 2*f N - 2*f m := by
    rw [← sum_Ico_sub (fun j => 2*f j) hm, ← sum_attach (Ico m N)]
    rfl
  rw [htel] at hs
  have hend : Real.exp (u N P N / 4) < (2 : ℝ)^(P-2) := by
    apply (Real.lt_log_iff_exp_lt (by positivity)).mp
    rw [Real.log_pow, Nat.cast_sub (by omega)]
    have h := mul_le_mul_of_nonneg_left c_bounds.1.le (Nat.cast_nonneg (α := ℝ) (P-2))
    rw [Nat.cast_sub (by omega)] at h
    unfold u
    unfold c at h
    push_cast at h ⊢
    linarith only [h, show (8:ℝ) ≤ P by exact_mod_cast hP]
  have hh : |∑ j, (z j : ℝ)| < (2 : ℝ) ^ (N + P - 1) := by
    refine (hs.trans (sub_le_self _ (by unfold f; positivity))).trans_lt ?_
    rw [show N + P - 1 = N + 1 + (P-2) by omega, pow_add, pow_succ']
    unfold f
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_left hend (by positivity)
  exact_mod_cast hh

end UniformDigits.Whole
