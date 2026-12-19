module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Polynomial.Job
public import RH.Digits.Comparison.DigitIndex
public import RH.Digits.Arithmetic.Basic

import RH.Tactics.Scl
import Mathlib.Data.Nat.Log

/-!
# Sizing calculations for upgrading high digits

For fixed exponent `C`, the seeds have some polynomial bounds (with respect to `m`, or
even its log). Also we want a polynomial bound (possibly larger exponent `D`) on
various quantities in the final digit. Here we introduce a parameter `B`, used as the
slack parameter in the jobs. We can take it to be a sufficiently high power of log m.
In particular:

* m^C ≤ exp B, and the jobs can afford a total birth error within the high-precision
  budget.
* q-adic depth `r` * slots (both determined by B and other parameters) fits in j.
* Using a correction small on the scale of a job (`Job.widthGoal`), then scaling,
  yields a log width less than the digit-index scale by a margin of many log B and even of B.

Many growth estimates use the `scl` tactic.
-/

/-- Compute the clock size before the initial bank or any coefficient is read. -/
@[expose] public def OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.jobWidth (q d A C B₀ m : ℕ) :=
  (B₀ + q + A + 2*d + C + 1) * (Nat.log 2 m + 1)^(C+1)

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open NumberField Primes Real

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/-- An exponent for the resulting digit. -/
def D (C : ℕ) : ℕ := C + 1

/-- Choice of slack parameter and numerical hypotheses. -/
structure Size (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ) where
  B : ℕ
  q_large : 1000000 ≤ Q.q
  q_le : Q.q ≤ B
  B_small : B ^ 500 ≤ s.b
  m_le : (s.m : ℝ) ≤ exp B
  poly_le : (s.m : ℝ) ^ C ≤ exp B
  width_le : (log s.m) ^ C ≤ B
  C_le : Q.C ≤ B
  c_lower : 1 / (B : ℝ) ≤ Q.c

/-- A power-of-two cutoff, computed from bit lengths alone. -/
def logCut (L J e f : ℕ) : ℕ :=
  let d := e*f
  let A := (Nat.log 2 L + 1)*f + (Nat.log 2 ((J+1)*(8*d+1)) + 1)*d
  2^(A + A/7 + 1)

lemma logCut_ok {b m L J e f : ℕ} (hb : 2 ≤ b) (hm : m = b ^ J)
    (bound : logCut L J e f ≤ b) :
    (L * (Nat.log 2 m + 1)^e)^f ≤ b := by
  let d := e*f
  let s := 8*d+1
  let A := (Nat.log 2 L + 1)*f + (Nat.log 2 ((J+1)*s) + 1)*d
  let n := Nat.log 2 b
  have hn : A + A/7 + 1 ≤ n := Nat.le_log_of_pow_le (by decide) bound
  have step : n+1 ≤ s * 2^(n/s) := by
    rw [mul_comm]
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by unfold s; omega : 0 < s)).mp Nat.lt_two_pow_self)
  have h : Nat.log 2 m + 1 ≤ (J+1)*s * 2^(n/s) := by
    rw [mul_assoc]
    refine (le_trans ?_ (Nat.mul_le_mul_left (J+1) step))
    have hh := Nat.log_monotone (b:=2) (hm.le.trans (Nat.pow_le_pow_left
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le J))
    rw [←pow_mul,Nat.log_pow (by decide)] at hh
    change Nat.log 2 m ≤ (n+1)*J at hh
    nlinarith
  have total : A + n/s*d ≤ n := by
    have pay : n/s*(8*d+1) ≤ n := Nat.div_mul_le_self n s
    rw [mul_add,← mul_assoc, mul_comm _ 8, mul_assoc] at pay
    omega
  have bits (u : ℕ) : u ≤ 2^(Nat.log 2 u + 1) := (Nat.lt_pow_succ_log_self (by decide) u).le
  rw [mul_pow,← pow_mul]
  refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (bits L) f)
    (Nat.pow_le_pow_left (h.trans (Nat.mul_le_mul_right _ (bits _))) d)) ?_
  rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact (Nat.pow_le_pow_right (by decide) total).trans (Nat.pow_log_le_self 2 (by omega : b ≠ 0))

def jobFactor (q d A C B₀ : ℕ) : ℕ := B₀ + q + A + 2*d + C + 1

def jobCut (q d A C B₀ J : ℕ) : ℕ := logCut (jobFactor q d A C B₀) J (C+1) 500

set_option exponentiation.threshold 512 in
/-- For a given upper bound A on the representative cost, all admissible
input scales above this integer cutoff have a specified clock parameter. -/
theorem size_spec (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    {A : ℕ} (hA : Q.C ≤ A) (s : Scale Q.q sa) (C B₀ : ℕ)
    (hb : jobCut Q.q (Module.finrank ℚ K) A C B₀ sa.J ≤ s.b) :
    ∃ sz : Size Q s C, B₀ ≤ sz.B ∧
      sz.B = jobWidth Q.q (Module.finrank ℚ K) A C B₀ s.m := by
  let d := Module.finrank ℚ K
  let a := Nat.log 2 s.m + 1
  let F := jobFactor Q.q d A C B₀
  let B := F * a^(C+1)
  have ha : 1 ≤ (a:ℝ) := by unfold a; exact_mod_cast (by omega : 1 ≤ Nat.log 2 s.m + 1)
  have Fpos : 1 ≤ F := by unfold F jobFactor; omega
  have hF : F ≤ B := Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)
  have hB : (B:ℝ) = (F:ℝ) * (a:ℝ)^(C+1) := by unfold B; push_cast; rfl
  have hm : 0 < (s.m:ℝ) := Nat.cast_pos.mpr s.m_pos
  have hlo : log s.m ≤ (a:ℝ) := by
    have h : (s.m:ℝ) < 2^a := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.m
    have low := log_le_log (by exact_mod_cast s.m_pos) h.le
    rw [log_pow] at low
    exact low.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
  have hpow : log s.m ≤ (a:ℝ)^(C+1) :=
    hlo.trans (le_self_pow₀ ha (by omega))
  have ff : 1 ≤ (F:ℝ) := by exact_mod_cast Fpos
  have bh : (a:ℝ)^(C+1) ≤ B := by
    rw [hB]; exact le_mul_of_one_le_left (by positivity) ff
  have hC : (C:ℝ) ≤ F := by exact_mod_cast (by unfold F jobFactor; omega : C ≤ F)
  have h0 := log_nonneg (show 1 ≤ (s.m:ℝ) by exact_mod_cast s.m_pos)
  have hsmall : B ^ 500 ≤ s.b :=
    logCut_ok (L:=F) (e:=C+1) (f:=500) s.b_ge s.m_eq hb
  have qB : Q.q ≤ B := by unfold F jobFactor at hF; omega
  have lo : (1:ℝ)/B ≤ Q.c := by
    have hq2 : (1:ℝ)/2 ≤ log Q.q := by
      have h2 := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
      linarith [log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ Q.q by exact_mod_cast Q.prime_q.two_le)]
    have hd : 2 * (d:ℝ) ≤ B := by
      exact_mod_cast (show 2*d ≤ B by unfold F jobFactor at hF; omega)
    have bpos : 0 < (B:ℝ) := Nat.cast_pos.mpr (by omega)
    have dpos : 0 < (d:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    apply (div_le_div_iff₀ bpos dpos).mpr
    linarith only [hd, mul_le_mul_of_nonneg_right hq2 bpos.le]
  refine ⟨⟨B,hq,qB,hsmall,(log_le_iff_le_exp hm).mp (hpow.trans bh),?_,?_,?_,lo⟩,?_,rfl⟩
  · apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow,hB]
    exact mul_le_mul hC hpow h0 (by positivity)
  · exact ((pow_le_pow_left₀ h0 hlo C).trans
      (pow_le_pow_right₀ ha (Nat.le_succ C))).trans bh
  · exact hA.trans (by exact_mod_cast (show A ≤ B by unfold F jobFactor at hF; omega))
  · change B₀ ≤ B
    unfold F jobFactor at hF; omega

/-- This cutoff suffices for the extra width in the clock upgrade. -/
lemma seed_margin_explicit (C : ℕ) {c R : ℝ} (hc : 0 ≤ c)
    (hR : exp (c + 2) ≤ R) :
    c + log R ^ C + log 2 ≤ log R ^ (D C) := by
  unfold D
  have hr := (le_log_iff_exp_le ((exp_pos _).trans_le hR)).mpr hR
  have h1 : 1 ≤ log R := by linarith
  rw [pow_succ]
  have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ h1 (n := C)) (sub_nonneg.mpr h1)
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

namespace Size

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C : ℕ} (sz : Size Q s C)

section

variable {M : ℝ} (lo : 1000 * (Q.q : ℝ) ≤ M) (hi : M ≤ (s.m : ℝ) ^ C)

/-- Instantiate clock parameters for any seed scale `M` within bounds. -/
def params : Params where
  q := Q.q
  m := s.m
  M := M
  B := sz.B
  q_lower := sz.q_large
  B_lower := sz.q_le
  m_lower := sz.B_small.trans s.b_le_m
  M_lower := lo
  m_upper := sz.m_le
  M_upper := hi.trans sz.poly_le

local notation "p" => sz.params lo hi

/-- All denominators can be cleared by β at the digit index. -/
lemma depth_le (d : Digit s) (hd : ¬ d.low) :
    (p).r * (p).d ≤ d.j := by
  have hj : s.N ≤ 2 * d.j := le_of_not_gt hd
  have h : 2 * ((p).r * (p).d) ≤ s.m * s.b ^ 2 := by
    dsimp only [Params.d, Params.r, params]
    scl only [sz.B_small, sz.q_large, sz.q_le]
  exact Nat.le_of_mul_le_mul_left (h.trans hj) (by decide)

lemma total_error (d : Digit s) (n nw nb : ℕ)
    (hw : nw ≤ s.m ^ C) (hb : nb ≤ (p).B ^ 3) :
    nw * (n * (nb * (p).tol)) ≤ n * (1 / d.R) := by
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  dsimp only [Params.tol, params] at hb ⊢
  scl (deepen := 2) only [sz.q_large, sz.q_le, sz.poly_le, sz.m_le, hw, hb,
    d.R_upper, d.R_pos]

/-- Width after summing over bits and scaling (exp B allowance for the number of bits). -/
lemma width_packet (j : ℕ) :
    j * Q.c - (p).d * ((p).r * Q.c) + ((p).d + 1) * Q.C +
      ((((p).B : ℝ) ^ 2 + Job.widthGoal p ((p).r * Q.c)) + (p).B) ≤
    j * Q.c - sz.B := by
  change _ ≤ _ - ((p).B : ℝ)
  have h :
      ((p).d + 1) * Q.C + ((p).B : ℝ) ^ 2 + 2 * ((p).B : ℝ) +
          (p).m * ((p).B : ℝ) ^ 200 ≤ (p).m * ((p).r * Q.c) := by
    dsimp only [Params.d, Params.r, params]
    scl only [sz.q_large, sz.q_le, sz.c_lower, sz.C_le, s.m_ge]
  unfold Job.widthGoal
  linear_combination h

end

lemma bits_le_exp : (sz.B : ℝ) ^ 3 ≤ exp sz.B := by
  scl only [sz.q_large, sz.q_le]

end Size

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
