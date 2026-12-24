import RH.Primes.Bands.BinaryIntervalsMesh

/-! A full closed band for both the prime test and the auxiliary records.
The powers of two translate the cells without changing their log lengths. -/

open Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Disk.Binary.Intervals

variable {J t : ℕ} {e : Fin (C J t) → ℤ}

theorem regular (hJ : 100000 ≤ J) (_hb : 2 ≤ b t)
    (he : ∀ i, -(t:ℤ) ≤ e i ∧ e i < t) :
    ∃ L : Band, RegularL (b t) (m J t) 2 L L ∧
      Restart.Prints (gridTable J t e 1) L := by
  obtain ⟨L,hL,len⟩ := printedBand e
  refine ⟨L,⟨?_,(count_le_cube hJ hL).trans
    (Nat.pow_le_pow_right (m_pos ..) (by decide : 3 ≤ 100)),
    ⟨?_,by simpa using len⟩,Set.Subset.refl _⟩,hL⟩
  · intro x hx
    obtain ⟨i,lo,hi⟩ := (full hL).mp hx
    have bp : 0 < (b t:ℝ) := Nat.cast_pos.mpr (b_pos _)
    have bp' : log (b t) = (t:ℝ) * log 2 := by simp [b,log_pow]
    have p : 0 < (2:ℝ)^(e i) := by positivity
    have c : 0 ≤ log 2 := log_nonneg (by norm_num)
    have h : -(t:ℝ) ≤ (e i:ℝ) := by exact_mod_cast (he i).1
    have k : (e i:ℝ)+1 ≤ (t:ℝ) := by exact_mod_cast (show e i + 1 ≤ (t:ℤ) from (he i).2)
    refine ⟨le_trans ?_ lo,hi.trans ?_⟩
    · rw [← log_le_log_iff (one_div_pos.mpr bp) (mul_pos p (z_pos ..)),
        log_edge,log_div one_ne_zero bp.ne',log_one,bp']
      linarith only [(log_z_bounds J t i).1,mul_le_mul_of_nonneg_right h c]
    · rw [← log_le_log_iff (mul_pos p (z_pos ..)) bp,log_edge,bp']
      linarith only [(log_z_bounds J t i).2,mul_le_mul_of_nonneg_right k c]
  · rw [Nat.cast_ofNat]
    intro x hx
    obtain ⟨i,j,lo,up⟩ := cell_cover J t (log x)
    refine ⟨e i - j,(full hL).mpr ⟨i,?_⟩⟩
    have p : 0 < (2:ℝ)^(e i) := by positivity
    have p' : 0 < (2:ℝ)^(e i-j) := by positivity
    rw [← log_le_log_iff (mul_pos p (z_pos ..)) (mul_pos hx p'),
      ← log_le_log_iff (mul_pos hx p') (mul_pos p (z_pos ..)),
      log_edge,log_edge,log_mul hx.ne' p'.ne',log_zpow,Int.cast_sub]
    constructor <;> linarith only [lo,up]

end Disk.Binary.Intervals
