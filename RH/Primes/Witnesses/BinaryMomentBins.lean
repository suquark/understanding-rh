import RH.Primes.Witnesses.BinaryMomentWitness
import RH.Primes.Tests.BinaryEndInteger

/-! Search over the complete rational intervals [(1+ε)^j,(1+ε)^(j+1)].
Stopping and membership use rational comparisons. The proof uses open-left
log intervals only for counting. The actual searches include both endpoints. -/

open Finset Real MeasureTheory
namespace Disk.Binary

private theorem end_of_bins (ε : ℚ) (hε : 0 < ε) (t : ℕ) :
    ∃ j : ℕ, (b t:ℚ) < (1+ε)^(j+1) := by
  have gt : 1 < 1+ε := lt_add_of_pos_right _ hε
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (b t:ℚ) gt
  exact ⟨j,hj.trans_le (pow_le_pow_right₀ gt.le (Nat.le_succ j))⟩

def binCount (ε : ℚ) (hε : 0 < ε) (t : ℕ) : ℕ :=
  Nat.find (end_of_bins ε hε t)

def binWitness (J t : ℕ) (e : Fin (C J t) → ℤ) (ε : ℚ) (j : ℕ) : Option ℚ :=
  firstWitness J t e ((1+ε)^j) ((1+ε)^(j+1))

def binFailures (J t : ℕ) (e : Fin (C J t) → ℤ) (ε : ℚ) (hε : 0 < ε) : Finset ℕ :=
  (range (binCount ε hε t)).filter fun j => binWitness J t e ε j = none

def binAnswers (J t : ℕ) (e : Fin (C J t) → ℤ) (ε : ℚ) (hε : 0 < ε) : List (Option ℚ) :=
  (List.range (binCount ε hε t)).map (binWitness J t e ε)

variable {ε : ℚ} {J t j : ℕ} {e : Fin (C J t) → ℤ}

theorem binCount_iff (hε : 0 < ε) :
    j < binCount ε hε t ↔ (1+ε)^(j+1) ≤ (b t:ℚ) := by
  constructor
  · intro hj
    exact not_lt.mp (Nat.find_min (end_of_bins ε hε t) hj)
  · intro fits
    by_contra! h
    have above : (b t:ℚ) < (1+ε)^(binCount ε hε t + 1) := Nat.find_spec (end_of_bins ε hε t)
    exact above.not_ge ((pow_le_pow_right₀ (le_add_of_nonneg_right hε.le)
      (Nat.succ_le_succ h)).trans fits)

theorem binAnswers_get (e : Fin (C J t) → ℤ) (hε : 0 < ε) (hj : j < binCount ε hε t) :
    (binAnswers J t e ε hε)[j]? = some (binWitness J t e ε j) := by
  simp [binAnswers,hj]

theorem binWitness_none (e : Fin (C J t) → ℤ) (hε : 0 < ε) (hj : j < binCount ε hε t) :
    binWitness J t e ε j = none ↔
    ∀ x ∈ Set.Icc ((1+(ε:ℝ))^j) ((1+(ε:ℝ))^(j+1)), ¬ Pass (m J t) (selected J t e x) := by
  have hb : 1 ≤ (b t:ℚ) := by exact_mod_cast b_pos t
  have lo : 1/(b t:ℚ) ≤ (1+ε)^j :=
    (div_le_self zero_le_one hb).trans (one_le_pow₀ (le_add_of_nonneg_right hε.le))
  simpa only [binWitness,Rat.cast_pow,Rat.cast_add,Rat.cast_one] using
    firstWitness_none lo ((binCount_iff hε).mp hj) e

private noncomputable def logBin (ε : ℚ) (j : ℕ) :=
  Set.Ioc ((j:ℝ)*log (1+ε)) (((j:ℝ)+1)*log (1+ε))

private theorem length_of_bins (hε : 0 < ε) (F : Finset ℕ) :
    volume (⋃ j ∈ F, logBin ε j) = ENNReal.ofReal (F.card * log (1+ε)) := by
  have h : 0 < log (1+(ε:ℝ)) :=
    log_pos (lt_add_of_pos_right _ (by exact_mod_cast hε))
  have sep {i j : ℕ} (hi : i < j) : Disjoint (logBin ε i) (logBin ε j) :=
    Set.Ioc_disjoint_Ioc_of_le (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hi : (i:ℝ)+1 ≤ j) h.le)
  have disj : Set.PairwiseDisjoint (↑F) (logBin ε) :=
    fun _ _ _ _ ne => (lt_or_gt_of_ne ne).elim sep (fun h => (sep h).symm)
  rw [measure_biUnion_finset disj (fun _ _ => measurableSet_Ioc)]
  simp only [logBin,Real.volume_Ioc,add_mul,one_mul,add_sub_cancel_left]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => h.le), sum_const,nsmul_eq_mul]

/-- Every unsuccessful search accounts for one full log interval inside
the exceptional set. No estimate on individual endpoints is needed here. -/
theorem binFailures_length (e : Fin (C J t) → ℤ) (hε : 0 < ε)
    (small : volume (bad J t e) < ENNReal.ofReal cap) :
    ((binFailures J t e ε hε).card:ℝ) * log (1+ε) < cap := by
  have he : 0 < (ε:ℝ) := by exact_mod_cast hε
  have lb : 0 ≤ log (b t) := log_nonneg (by exact_mod_cast b_pos t)
  have lt : 0 < log (1+(ε:ℝ)) := log_pos (by linarith)
  apply (ENNReal.ofReal_lt_ofReal_iff cap_pos).mp
  rw [← length_of_bins hε]
  apply lt_of_le_of_lt (measure_mono ?_) small
  intro u hu
  obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp hu
  obtain ⟨mem,none⟩ := mem_filter.mp hi
  have inside := mem_range.mp mem
  have fits : (1+(ε:ℝ))^(i+1) ≤ b t := by exact_mod_cast (binCount_iff hε).mp inside
  have lo : (1+(ε:ℝ))^i ≤ exp u := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
    exact hu.1.le
  have hi : exp u ≤ (1+(ε:ℝ))^(i+1) := by
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_pow,log_exp,Nat.cast_add,Nat.cast_one]
    exact hu.2
  have u0 : 0 ≤ u := (mul_nonneg (Nat.cast_nonneg i) lt.le).trans hu.1.le
  have u1 : u ≤ log (b t) :=
    (le_log_iff_exp_le (by exact_mod_cast b_pos t)).mpr (hi.trans fits)
  exact ⟨⟨(neg_nonpos.mpr lb).trans u0,u1⟩,(binWitness_none e hε inside).mp none _ ⟨lo,hi⟩⟩

end Disk.Binary
