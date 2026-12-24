import RH.Primes.Tests.BinaryEndLength

/-! A failed gap has a prime in its list, so it fits in one translated
cell for that prime. No lower bound on its width is needed. -/

open Real Finset
namespace Disk.Binary

variable {J t : ℕ} {e : Fin (C J t) → ℤ} {d : ℚ × ℚ}

/-- The empty list passes the integer test, even before taking logs. -/
theorem failed_nonempty (hd : d ∈ failed J t e) :
    (selected J t e d.2).Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  intro h
  have bad := (mem_failed.mp hd).2.2.2
  rw [h] at bad
  apply bad
  simp only [Pass,period,growth,prod_empty,one_pow,pow_one]
  have := m_pos J t
  exact Nat.succ_le_of_lt (by positivity)

theorem failed_upper (hd : d ∈ failed J t e) : (d.2:ℝ) ≤ 2*(d.1:ℝ) := by
  obtain ⟨p,hp⟩ := failed_nonempty hd
  obtain ⟨h,i,lo,up⟩ := (mem_selected p d.2).mp hp
  rw [endpoint_cast] at lo up
  have left := (failed_clear hd h i _ (Or.inl rfl)).resolve_right lo.not_ge
  have z₁ : 1 ≤ z J t i.val := le_add_of_nonneg_right (by positivity)
  have z₂ := (log_le_log_iff (z_pos J t (i.val+1)) (by norm_num : (0:ℝ)<2)).mp
    (log_z_bounds J t i).2
  have le : z J t (i.val+1) ≤ 2*z J t i.val :=
    z₂.trans (le_mul_of_one_le_right (by norm_num) z₁)
  refine up.trans (le_trans ?_ (mul_le_mul_of_nonneg_left left (by norm_num)))
  rw [← mul_div_assoc,← mul_assoc,← mul_assoc,mul_comm 2 ((2:ℝ)^(e i)),mul_assoc _ 2]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left le (by positivity)) (by positivity)) (by positivity)

end Disk.Binary
