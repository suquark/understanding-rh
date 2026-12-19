module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Expansion.Sizing
import RH.Tactics.Scl

public import RH.Digits.Comparison.DigitIndex
public import RH.Digits.Arithmetic.Defs
import RH.Digits.Arithmetic.Basic

/-!
# Scalar estimates for accumulating digits

Fix a natural offset before varying the scale. A high digit at distance
`k` from the end uses precision `(k+pad+1)^20`. With a sufficiently
large fixed offset, its excess log width plus `2 log k` fits in
`c k + pad`. The same allowance pays for every scale.
We charge both price errors and width errors to a `1/k^2` schedule.

`D` denotes the uniform digit size/error constant in `HasDigitCircuits`
(not a site). `Fits` says the width bounds can cover both initialization
and each step.

The scale cutoffs below use integer arithmetic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Primes Real Filter

/-- The offset fixes the high-digit precision and carry alphabet.
The second component counts the extra digits in the initial output. -/
structure Plan where
  pad : ℕ
  extra : ℕ

/-- Credit at the start of step `j`: charge errors from that
step to the increment `credit (j + 1) - credit j`. -/
def credit (N j : ℕ) : ℝ := 2 / ((N : ℝ) - j + 1)

lemma credit_nonneg {N j : ℕ} (h : j ≤ N) : 0 ≤ credit N j :=
  div_nonneg (by norm_num) (add_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by norm_num))

lemma credit_end (N : ℕ) : credit N N = 2 := by simp [credit]

private lemma credit_step {N j : ℕ} (h : j < N) :
    credit N j + 1 / ((N : ℝ) - j) ^ 2 ≤ credit N (j + 1) := by
  have h' : (j : ℝ) + 1 ≤ N := by exact_mod_cast h
  unfold credit
  push_cast
  rw [← sub_sub, sub_add_cancel]
  have hpos : 0 < (N : ℝ) - j := by linarith
  field_simp
  linarith

/-- Adding a vector/signal of log width `z` costs at most the credit increment. -/
private lemma add_exp_le {N j : ℕ} (h : j < N) {w z : ℝ}
    (hz : z + log (((N : ℝ) - j) ^ 2) ≤ w) :
    exp (w + credit N j) + exp z ≤ exp (w + credit N (j + 1)) := by
  have ht : 0 < ((N : ℝ) - j) ^ 2 :=
    pow_pos (sub_pos.mpr (by exact_mod_cast h)) _
  let t := 1 / ((N : ℝ) - j) ^ 2
  have hz' : exp z ≤ exp (w + credit N j) * t := by
    dsimp [t]
    rw [← mul_div_assoc, mul_one, le_div_iff₀ ht]
    nth_rw 1 [← exp_log ht]
    rw [← Real.exp_add, exp_le_exp]
    exact hz.trans (le_add_of_nonneg_right (credit_nonneg h.le))
  calc
    _ ≤ exp (w + credit N j) + exp (w + credit N j) * t := by gcongr
    _ ≤ exp (w + credit N j) * exp t := by
      rw [← mul_one_add]
      gcongr
      linarith [Real.add_one_le_exp t]
    _ ≤ _ := by
      rw [← Real.exp_add, exp_le_exp, add_assoc]
      exact add_le_add le_rfl (credit_step h)

variable {sa : ScaleParams}

/-- Pay one unit of normalized digit losses with a credit increment. -/
lemma credit_step_τ {q : ℕ} {s : Scale q sa} (d : Digit s) :
    credit s.N d.j + d.τ ≤ credit s.N (d.j + 1) := by
  apply le_trans _ (credit_step d.lt)
  rw [Digit.τ, ← one_div]
  have hk : 0 < (s.N : ℝ) - d.j := sub_pos.mpr (by exact_mod_cast d.lt)
  have hm : 1 ≤ (s.m : ℝ) := by exact_mod_cast s.m_pos
  have hr : (s.N : ℝ) - d.j ≤ d.r := by
    by_cases hd : d.low
    · rw [d.r_low hd]
      exact (sub_le_self _ (by positivity)).trans <|
        s.N_le.trans (pow_le_pow_right₀ hm (by decide))
    · rw [d.r_high hd]
      exact le_add_of_nonneg_right (by positivity)
  refine add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
  exact (pow_le_pow_left₀ hk.le hr 2).trans (pow_le_pow_right₀ d.one_le_r (by decide))

variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)

/-- Log width of output `y`. -/
def outputWidth (plan : Plan) (m : ℕ) : ℝ :=
  ((m : ℝ) + plan.extra) * Q.c + Q.C

/-- Log width for the accumulator `w`. -/
def accWidth (plan : Plan) (s : Scale Q.q sa) (j : ℕ) : ℝ :=
  s.N * Q.c + plan.pad + credit s.N j

/-- Conditions ensuring that width bounds propagate. -/
structure Fits (D : ℕ) (plan : Plan) (s : Scale Q.q sa) : Prop where
  initial : outputWidth Q plan s.m ≤ accWidth Q plan s s.m
  step (d : Digit s) (h : d.pad.val = plan.pad) :
    exp (accWidth Q plan s d.j) +
      exp (d.j * Q.c + (if d.low then (s.m : ℝ) else 1) * (log d.R) ^ D) ≤
    exp (accWidth Q plan s (d.j + 1))

lemma half_le_log : 1/2 ≤ log Q.q := by
  have h : (2 : ℝ) ≤ Q.q := by exact_mod_cast Q.prime_q.two_le
  linarith only [log_le_log (by norm_num) h,
    one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]

/-- If u reaches the dyadic cut, the whole logarithmic power costs
at most u divided by 8d. -/
private lemma log_power_cut {D : ℕ} (hd : 0 < D) (cap : D ≤ 20000300) {u z : ℝ}
    (hz : 1 ≤ z) (hu : z^2 * ((2:ℝ)^34)^D ≤ u) :
    z * log (u^20)^D ≤ u := by
  let L := (2:ℝ)^34
  have zl : 0 < z := by linarith
  have lp : 0 < L := by unfold L; positivity
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  have h : L^D ≤ u := (le_mul_of_one_le_left (pow_nonneg lp.le D) (one_le_pow₀ hz)).trans hu
  have up : 0 < u := (pow_pos lp D).trans_le h
  let v := (log u - D * log L) / (2 * D)
  have vp : 0 ≤ v := by
    have a := log_le_log (pow_pos lp D) h
    rw [log_pow] at a
    exact div_nonneg (sub_nonneg.mpr a) (by positivity)
  have eq : 2 * D * v = log u - D * log L := by
    unfold v
    field_simp
  have h₀ : log L ≤ 34 := by
    unfold L
    rw [log_pow]; norm_num; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have num : 20 * D * 34 ≤ L := by
    have hD : (D:ℝ) ≤ 20000300 := by exact_mod_cast cap
    unfold L; linarith
  have a : log (u^20) ≤ L * exp v := by
    rw [log_pow]; push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp v) lp.le)
    linarith only [eq,num,mul_le_mul_of_nonneg_left h₀ dp.le,
      mul_le_mul_of_nonneg_right (show 40 * (D:ℝ) ≤ L by linarith) vp]
  have b : z^2 * ((L * exp v)^D) ^ 2 ≤ u^2 := by
    have eq' : ((exp v)^D)^2 = u / L^D := by
      rw [← exp_nat_mul, sq, ← exp_add, show (D:ℝ)*v + D*v = log u - D*log L by linarith only [eq],
        exp_sub,exp_log up,exp_nat_mul,exp_log lp]
    rw [mul_pow, mul_pow, eq']
    convert mul_le_mul_of_nonneg_right hu up.le using 1
    · change _ = z^2 * L^D * u
      field_simp
    · ring
  have hu1 : 1 ≤ u := (one_le_pow₀ (by unfold L; norm_num : 1 ≤ L)).trans h
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg (one_le_pow₀ hu1)) a D) zl.le).trans
  rw [← mul_pow] at b
  exact le_of_sq_le_sq b up.le

/-- Any shift that covers the logarithmic cost works. The lower
bound on the pulse precision is checked at the pulse itself. -/
theorem offset_fits (D t : ℕ) (hd : 0 < D) (cap : D ≤ 20000300)
    (cost : (8*Module.finrank ℚ K)^2*(2^34)^D ≤ t) :
    ∀ k : ℝ, 1 ≤ k →
      log ((k + ((t:ℝ) + 1)) ^ 20) ^ D + log (k ^ 2) ≤ Q.c * k + t := by
  let d := Module.finrank ℚ K
  have he : 1 ≤ (d:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have dc : Q.c * (d:ℝ) = log Q.q := div_mul_cancel₀ _ (by linarith)
  intro k hk
  let u := k + ((t:ℝ)+1)
  have hu : (8*(d:ℝ))^2 * ((2:ℝ)^34)^D ≤ u := by
    refine le_trans (b:=(t:ℝ)) ?_ (by unfold u; linarith)
    exact_mod_cast cost
  have cut := log_power_cut hd cap (by linarith : 1 ≤ 8*(d:ℝ)) hu
  have h : 2 ≤ u := by unfold u; linarith
  have he' : 1 ≤ log (u^20) := by
    rw [log_pow]; push_cast
    linarith [log_le_log (by norm_num : (0:ℝ)<2) h, one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  have hku : k ≤ u := by unfold u; linarith [Nat.cast_nonneg (α:=ℝ) t]
  have small : log (k^2) ≤ log (u^20)^D := by
    apply le_trans _ (le_self_pow₀ he' hd.ne')
    exact log_le_log (sq_pos_of_pos (by linarith)) ((pow_le_pow_left₀ (by linarith) hku 2).trans
      (pow_le_pow_right₀ (by linarith) (by decide)))
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by linarith)
  change (d:ℝ) * (log (u^20)^D + log (k^2)) ≤ d * (Q.c*k + t)
  have b₁ := mul_le_mul_of_nonneg_right (show 1/2 ≤ Q.c * (d:ℝ) from dc.symm ▸ half_le_log Q)
    (show 0 ≤ k by linarith)
  have b₂ := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) t)
  have b₃ := mul_le_mul_of_nonneg_left small (show 0 ≤ (d:ℝ) by linarith)
  linarith only [cut,b₁,b₂,b₃,h,show u = k + ((t:ℝ)+1) from rfl, hk,Nat.cast_nonneg (α:=ℝ) t]

/-- The clock already pays for the full low-digit error. -/
private lemma low_clock (s : Scale Q.q sa) {C : ℕ} (hc : 0 < C)
    (sz : Clock.Upgrade.Size Q s C) {k : ℝ}
    (hk : 0 < k) (hl : (s.N:ℝ) ≤ 2*k) (hu : k ≤ s.N) :
    s.m * (log ((s.m:ℝ)^100)) ^ (Clock.Upgrade.D C) + log (k ^ 2) ≤ Q.c * k := by
  have hm : 100 ≤ log s.m := by
    rw [s.m_eq,Nat.cast_pow,log_pow]
    have h₂ : 1/2 ≤ log s.b := by
      linarith only [log_le_log (by norm_num : (0:ℝ)<2)
        (show (2:ℝ) ≤ s.b by exact_mod_cast s.b_ge), one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
    exact le_trans (by norm_num : (100:ℝ) ≤ 100000*(1/2)) (mul_le_mul
      (by exact_mod_cast sa.J_large) h₂ (by norm_num) (by positivity))
  have hpow : (log ((s.m:ℝ)^100)) ^ (Clock.Upgrade.D C) ≤ (sz.B:ℝ)^400 := by
    have h₁ : 1 ≤ log s.m := by linarith
    have h₀ := zero_le_one.trans h₁
    calc
      _ ≤ ((log s.m)^2) ^ (Clock.Upgrade.D C) := by
        rw [log_pow,sq]; push_cast
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hm h₀) _
      _ ≤ ((log s.m)^C)^400 := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ h₁ (by unfold Clock.Upgrade.D; omega)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) sz.width_le _
  have hlog : log (k^2) ≤ 6*sz.B := by
    have h := log_le_log hk (hu.trans s.N_le)
    rw [log_pow] at h
    rw [log_pow]
    push_cast at h ⊢
    linarith only [h,(log_le_iff_le_exp (Nat.cast_pos.mpr s.m_pos)).mpr sz.m_le]
  refine (add_le_add (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg s.m)) hlog).trans ?_
  rw [Scale.N,Nat.cast_mul,Nat.cast_pow] at hl
  scl only [s.m_ge, sz.B_small, sz.q_large, sz.q_le, sz.c_lower, hl, hk]

/-- The same clock and width bounds suffice for initialization and every step. -/
theorem fits_at_offset_from (t a : ℕ) (s : Scale Q.q sa) {C : ℕ}
    (hwidth : (a:ℝ) * Q.c + Q.C ≤ s.m * Q.c)
    (hc : 0 < C) (cap : C ≤ 200002) (sz : Clock.Upgrade.Size Q s C)
    (cost : (8*Module.finrank ℚ K)^2*(2^34)^(Clock.Upgrade.D C) ≤ t) :
    Fits Q (Clock.Upgrade.D C) ⟨t,a⟩ s := by
  let D := Clock.Upgrade.D C
  have hh := offset_fits Q D t (by unfold D Clock.Upgrade.D; omega)
    (by unfold D Clock.Upgrade.D; omega) cost
  constructor
  · apply le_trans _ (le_add_of_nonneg_right (credit_nonneg s.m_le_N))
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [Scale.N, Nat.cast_mul, Nat.cast_pow]
    have hb : (2:ℝ) ≤ (s.b:ℝ)^2 := by
      have : (2:ℝ) ≤ s.b := by exact_mod_cast s.b_ge
      nlinarith
    change ((s.m:ℝ)+a) * Q.c + Q.C ≤ _
    linarith only [hwidth, mul_le_mul_of_nonneg_right hb
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.m) Q.c_pos.le)]
  intro d hp
  apply add_exp_le d.lt
  rw [add_assoc, ← le_sub_iff_add_le', add_sub_right_comm, ← sub_mul, mul_comm _ Q.c]
  by_cases hd : d.low
  · rw [ite_eq_left hd, d.R_low hd]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    have h : 2 * (d.j:ℝ) < s.N := by exact_mod_cast hd
    exact low_clock Q s hc sz (by linarith) (by linarith) (sub_le_self _ (by positivity))
  · rw [ite_eq_right hd, one_mul, Digit.R, d.r_high hd, show d.pad.val = t from hp]
    exact hh _ (by rw [le_sub_iff_add_le, add_comm]; exact_mod_cast d.lt)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
