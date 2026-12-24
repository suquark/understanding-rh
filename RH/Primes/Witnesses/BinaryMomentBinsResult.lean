import RH.Primes.Witnesses.BinaryMomentBinsMass

/-! The arithmetic consequence for a rational error and a prescribed
lower bound on X. One accepted exponent works for all shift vectors,
although the returned witnesses and failed indices can vary. -/

open Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Disk.Binary

variable {ε : ℚ} {J t j : ℕ} {e : Fin (C J t) → ℤ}

/-- The finite scan contains every prime in the requested translated cells.
In particular the sum in the result has no additional upper cutoff. -/
theorem all_selected {s : ℝ} (hs : 1/(b t:ℝ) ≤ s)
    (he : ∀ i, -(t:ℤ) ≤ e i ∧ e i < t) (p : Nat.Primes) :
    p ∈ selected J t e s ↔ ∃ i, (2:ℝ)^(e i)*z J t i.val < s*p.val/X J t ∧
      s*p.val/X J t ≤ (2:ℝ)^(e i)*z J t (i.val+1) := by
  classical
  rw [selected,Finset.mem_filter,and_iff_right_iff_imp]
  rintro ⟨i,_,hi⟩
  have z2 := (log_le_log_iff (z_pos J t (i.val+1)) (by norm_num : (0:ℝ)<2)).mp
    (log_z_bounds J t i).2
  have top : (2:ℝ)^(e i)*z J t (i.val+1) ≤ (b t:ℝ) := by
    calc
      _ ≤ (2:ℝ)^(e i)*2 := mul_le_mul_of_nonneg_left z2 (by positivity)
      _ = (2:ℝ)^(e i+1) := (zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0) _).symm
      _ ≤ (2:ℝ)^(t:ℤ) := zpow_le_zpow_right₀ (by norm_num) (he i).2
      _ = _ := by simp [b]
  have b0 : 0 < (b t:ℝ) := by exact_mod_cast b_pos t
  have x0 : 0 < (X J t:ℝ) := by exact_mod_cast X_pos J t
  have bd : (p.val:ℝ) ≤ U J t := by
    rw [U,Nat.cast_mul,Nat.cast_pow]
    have h := (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg p.val)).trans
      ((div_le_iff₀ x0).mp (hi.trans top))
    field_simp at h
    linarith only [h]
  exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast bd)))

theorem fraction_of_failures (hε : 0 < ε) (half : ε < 1/2) {N : ℕ}
    (lo : requestedA ε N ≤ t) (hJ : 100000 ≤ J) (ok : checkScale J t = true)
    (he : ∀ i, -(t:ℤ) ≤ e i ∧ e i < t) :
    ((binFailures J t e ε hε).card:ℚ) < ε * binCount ε hε t := by
  have h := binFailures_length e hε (checkScale_sound hJ ok e he)
  have l := log_room hε half lo
  have he' : 0 < (ε:ℝ) := by exact_mod_cast hε
  have less := lt_of_mul_lt_mul_right (h.trans l) (log_pos (by linarith : (1:ℝ) < 1+ε)).le
  exact_mod_cast less

theorem binWitness_good (hε : 0 < ε) (hJ : requestedJ ε ≤ J)
    (hb : 1 < b t) (big : (2000*J)^2 ≤ b t)
    (he : ∀ i, -(t:ℤ) ≤ e i ∧ e i < t) {s : ℚ} (found : binWitness J t e ε j = some s) :
    (1+ε)^j ≤ s ∧ s ≤ (1+ε)^(j+1) ∧
    (∀ p : Nat.Primes, p ∈ selected J t e s ↔
      ∃ i, (2:ℝ)^(e i)*z J t i.val < (s:ℝ)*p.val/X J t ∧
        (s:ℝ)*p.val/X J t ≤ (2:ℝ)^(e i)*z J t (i.val+1)) ∧
    ∑ p ∈ selected J t e s, dLog p < log 2 + (X J t:ℝ) ^ (-(1:ℝ)/2+ε) := by
  obtain ⟨mem,pass,_⟩ := firstWitness_iff.mp found
  obtain ⟨lo,hi⟩ := probe_bounds mem
  have pos : 1 ≤ s := (one_le_pow₀ (le_add_of_nonneg_right hε.le)).trans lo
  have low : 1/(b t:ℝ) ≤ s := (div_le_self zero_le_one
    (by exact_mod_cast hb.le)).trans (by exact_mod_cast pos)
  exact ⟨lo,hi,all_selected low he,((pass_iff (m_pos J t) _).mp pass).trans_lt
    (add_lt_add_right (bin_error hε hJ hb big) _)⟩

end Disk.Binary
