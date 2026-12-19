module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Primes.Bands.Scale

/-!
# Digit index and precision

Scales use the integer parameter `b` in place of `m^ξ`, so no rounding
is needed for `N`. High digits use a fixed offset, chosen before the scale.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes

variable {q : ℕ} {sa : ScaleParams}

/-- Cutoff for sharing, in digits. -/
def Primes.Scale.N (s : Scale q sa) : ℕ := s.m * s.b ^ 2

lemma Primes.Scale.m_le_N (s : Scale q sa) : s.m ≤ s.N :=
  Nat.le_mul_of_pos_right _ (pow_pos s.b_pos _)

lemma Primes.Scale.N_le (s : Scale q sa) : (s.N : ℝ) ≤ (s.m : ℝ) ^ 3 := by
  rw [Scale.N, Nat.cast_mul, Nat.cast_pow, pow_succ' _ 2]
  gcongr
  exact s.b_le_m

/-- Index of a digit between multiplicity (inclusive) and cutoff (exclusive). -/
@[ext]
structure Digit (s : Scale q sa) where
  j : ℕ
  ge : s.m ≤ j
  lt : j < s.N
  pad : Fin s.m
  deriving DecidableEq

namespace Digit

variable {s : Scale q sa}

/-- Low digit (vs high). -/
def low (d : Digit s) : Prop := 2 * d.j < s.N

instance (d : Digit s) : Decidable d.low := inferInstanceAs (Decidable (_ < _))

/-- Base for precision. -/
def r (d : Digit s) : ℝ :=
  if d.low then (s.m : ℝ) ^ 5 else s.N - (d.j : ℝ) + (d.pad.val + 1 : ℝ)

/-- Precision. -/
def R (d : Digit s) : ℝ := d.r ^ 20

/-- Test depth. -/
def τ (d : Digit s) : ℝ := (d.r ^ 10)⁻¹

variable (d : Digit s)

-- Install a canonical Fintype to avoid instance diamonds downstream.

lemma r_low (h : d.low) : d.r = (s.m : ℝ) ^ 5 :=
  ite_eq_left h

lemma R_low (h : d.low) : d.R = (s.m : ℝ) ^ 100 := by
  rw [R, d.r_low h, ← pow_mul]

lemma r_high (h : ¬ d.low) : d.r = s.N - (d.j : ℝ) + (d.pad.val + 1 : ℝ) :=
  ite_eq_right h

lemma r_lower : max 2 (d.pad.val + 1 : ℝ) ≤ d.r := by
  by_cases h : d.low
  · rw [d.r_low h]
    have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
    exact le_trans (max_le (by exact_mod_cast s.m_ge) (by exact_mod_cast d.pad.isLt))
      (le_self_pow₀ hm (by decide))
  rw [d.r_high h]
  have h₀ : (d.j:ℝ) + 1 ≤ s.N := by exact_mod_cast d.lt
  exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) d.pad.val]) (by linarith)

lemma r_upper : d.r ≤ (s.m : ℝ) ^ 5 := by
  by_cases h : d.low
  · exact (d.r_low h).le
  rw [d.r_high h]
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  have hp : (d.pad.val : ℝ) + 1 ≤ d.j := by exact_mod_cast d.pad.isLt.trans_le d.ge
  exact le_trans (show _ ≤ (s.N:ℝ) by linarith) (s.N_le.trans
    (pow_le_pow_right₀ hm (by decide)))

lemma one_le_r : 1 ≤ d.r := by linarith [(max_le_iff.mp d.r_lower).1]

lemma r_pos : 0 < d.r := zero_lt_one.trans_le d.one_le_r

lemma R_upper : d.R ≤ (s.m : ℝ) ^ 100 := by
  rw [R, show (100 : ℕ) = 5 * 20 from rfl, pow_mul]
  exact pow_le_pow_left₀ d.r_pos.le d.r_upper _

lemma one_le_R : 1 ≤ d.R := one_le_pow₀ d.one_le_r

lemma R_pos : 0 < d.R := zero_lt_one.trans_le d.one_le_R

lemma one_le_log_R : 1 ≤ Real.log d.R := by
  have hr : (2 : ℝ) ≤ d.r := (max_le_iff.mp d.r_lower).1
  rw [R, Real.log_pow]
  norm_num
  linarith [Real.log_le_log (by norm_num) hr,
    Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]

lemma τ_pos : 0 < d.τ := inv_pos.mpr (pow_pos d.r_pos _)

lemma τ_le_one : d.τ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ d.one_le_r)

lemma τ_sq : d.τ ^ 2 = d.R⁻¹ := by
  rw [τ, inv_pow, ← pow_mul, R]

end Digit
end OAI.NumberTheory.ExtendedRiemannHypothesis
