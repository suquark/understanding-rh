import RH.Primes.Witnesses.BinaryMomentBins

/-! Parameters and numerical bounds for the rational-bin consequence.
All exponents and tested intervals are computed before the shifts are read. -/

open Real MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Disk.Binary

def requestedJ (ε : ℚ) : ℕ := max 100000 ⌈26/ε⌉₊
def requestedA (ε : ℚ) (N : ℕ) : ℕ := max N (1 + ⌈(C₀:ℚ)/ε⌉₊)

theorem requestedJ_ge (ε : ℚ) : 100000 ≤ requestedJ ε := le_max_left ..
theorem requestedA_pos (ε : ℚ) (N : ℕ) : 0 < requestedA ε N :=
  lt_of_lt_of_le (Nat.add_pos_left (by decide) _) (le_max_right ..)

variable {ε : ℚ} {J t N : ℕ}

theorem requested_gt (lo : requestedA ε N ≤ t) (J : ℕ) : N < X J t := by
  have ht : N < b t := lt_of_le_of_lt ((le_max_left ..).trans lo) Nat.lt_two_pow_self
  exact ht.trans_le ((Nat.le_self_pow (by decide : 100 ≠ 0) (b t)).trans
    (Nat.le_mul_of_pos_left _ (pow_pos (m_pos ..) _)))

/-- The stopping point is exactly X^ν for the stated ν. -/
theorem binary_radius (hb : 1 < b t) (J : ℕ) :
    (X J t:ℝ) ^ (1 / (2*(J:ℝ)+100)) = b t := by
  have x0 : 0 < (X J t:ℝ) := by exact_mod_cast X_pos J t
  have b0 : 0 < (b t:ℝ) := by exact_mod_cast b_pos t
  apply (log_injOn_pos (rpow_pos_of_pos x0 _) b0)
  rw [log_rpow x0, X_cast, m, primeLog J hb]
  field_simp

theorem log_room (hε : 0 < ε) (half : ε < 1/2) (lo : requestedA ε N ≤ t) :
    cap < (ε:ℝ) * binCount ε hε t * log (1+ε) := by
  have he : 0 < (ε:ℝ) := by exact_mod_cast hε
  have small : ε < 1 := half.trans (by norm_num)
  have gain : log (1+(ε:ℝ)) < log 2 :=
    log_lt_log (by positivity) (by linarith [show (ε:ℝ)<1 by exact_mod_cast small])
  have last : (b t:ℚ) < (1+ε)^(binCount ε hε t+1) :=
    not_le.mp fun h => (lt_irrefl _) ((binCount_iff hε).mpr h)
  have g := log_lt_log (by exact_mod_cast b_pos t : (0:ℝ) < b t)
    (by exact_mod_cast last : (b t:ℝ) < (1+(ε:ℝ))^(binCount ε hε t+1))
  rw [log_pow,b,Nat.cast_pow,log_pow] at g
  push_cast at g
  have wt : ((t:ℝ)-1)*log 2 < (binCount ε hε t:ℝ)*log (1+ε) := by
    linarith only [g,gain]
  have h : 1 + (C₀:ℚ)/ε ≤ t :=
    (add_le_add (le_refl 1) (Nat.le_ceil _)).trans
      (by exact_mod_cast (le_max_right N _).trans lo)
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at h'
  have size : (C₀:ℝ) ≤ ((t:ℝ)-1)*ε := (div_le_iff₀ he).mp (by linarith only [h'])
  unfold cap
  calc
    _ ≤ ((t:ℝ)-1)*ε*log 2 := mul_le_mul_of_nonneg_right size (log_nonneg (by norm_num))
    _ = (ε:ℝ)*(((t:ℝ)-1)*log 2) := by ring
    _ < _ := by rw [mul_assoc (ε:ℝ) (binCount ε hε t:ℝ)]; exact mul_lt_mul_of_pos_left wt he

private theorem log_mass (J t : ℕ) (big : (2000*J)^2 ≤ b t) :
    32*log (m J t) ≤ (b t:ℝ) := by
  have b0 : 0 ≤ (b t:ℝ) := by positivity
  have low : 2000 * (J:ℝ) ≤ √(b t:ℝ) :=
    (le_sqrt (by positivity) b0).mpr (by exact_mod_cast big)
  have l := log_le_self (sqrt_nonneg (b t:ℝ))
  rw [log_sqrt b0] at l
  rw [m, Nat.cast_pow, log_pow]
  calc
    _ ≤ 64 * (J:ℝ) * √(b t:ℝ) := by
      linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg J)]
    _ ≤ √(b t:ℝ) * √(b t:ℝ) := mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α:=ℝ) J]) (sqrt_nonneg _)
    _ = _ := mul_self_sqrt b0

theorem bin_error (hε : 0 < ε) (hJ : requestedJ ε ≤ J)
    (hb : 1 < b t) (big : (2000*J)^2 ≤ b t) :
    32*log (m J t)/m J t < (X J t:ℝ) ^ (-(1:ℝ)/2+ε) := by
  have he : 0 < (ε:ℝ) := by exact_mod_cast hε
  have h : 26/ε ≤ (J:ℚ) := (Nat.le_ceil _).trans
    (by exact_mod_cast ((max_le_iff.mp hJ).2))
  have heJ : (26:ℝ) ≤ J*(ε:ℝ) := by exact_mod_cast (div_le_iff₀ hε).mp h
  have p : 1-(J:ℝ) < (-(1:ℝ)/2+ε)*(2*J+100) := by linarith
  have b1 : 1 < (b t:ℝ) := by exact_mod_cast hb
  have b0 := zero_lt_one.trans b1
  have m0 : 0 < (m J t:ℝ) := by exact_mod_cast m_pos J t
  have x0 : 0 < (X J t:ℝ) := by exact_mod_cast X_pos J t
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (log_mass J t big) m0.le) ?_
  rw [←log_lt_log_iff (div_pos b0 m0) (rpow_pos_of_pos x0 _),
    log_div b0.ne' m0.ne',log_rpow x0, X_cast,m,primeLog J hb,Nat.cast_pow,log_pow]
  linarith only [mul_lt_mul_of_pos_right p (log_pos b1)]

end Disk.Binary
