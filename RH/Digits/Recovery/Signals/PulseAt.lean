module
public import RH.Digits.Recovery.Lower.Rate
public import RH.Digits.Recovery.Low.TurnReport
public import RH.Digits.Recovery.Low.LowOn
public import RH.Digits.Slot.CircuitScale
public import RH.Digits.Recovery.High.HighOn
import all RH.Digits.Recovery.Circuits.Pulse
import RH.Digits.Recovery.Depth.Probe
import RH.Digits.Recovery.Tangent.Transfer
import RH.Digits.Recovery.Lower.Proof
public import RH.Digits.Recovery.Splitting.Tree
public import RH.Digits.Recovery.Splitting.Wall
public import RH.Digits.Recovery.Splitting.Basic
public import RH.Geometry.Width.Cell
public import RH.Digits.Arithmetic.Defs
public import RH.Digits.Labels.Holds
public import RH.Digits.Recovery.Circuits.Defs
public import RH.Digits.Recovery.Splitting.Binary
import RH.Digits.Labels.Mask
import RH.Digits.Labels.Read
import RH.Coefficients.Masks.Defs
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Sectors.Law

import RH.Tactics.Pulse
import RH.Digits.Recovery.Circuits.Square
import RH.Digits.Comparison.FrameExistence
import RH.Digits.Labels.MaskConvexity
import RH.Digits.Arithmetic.Defs
import RH.Digits.Comparison.Aperture
import RH.Digits.Comparison.DigitIndex
import RH.Digits.Arithmetic.Width
import all RH.Digits.Recovery.Circuits.Digits
import RH.Digits.Recovery.Circuits.CircuitOps

/-! # Pulse and localized seeds at one prescribed scale

The large precision required for the pulse already implies log m ≥ 10⁶.
For the actual exponent C = 200000 this also pays for the cut. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes Reflection.Mirror Birth NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] [IntegralChart K]

def pulseCut (K : Type) [Field K] [NumberField K] (q U V : ℕ) : ℕ :=
  max (Fan.fieldCut K U) (max (1000*q^2) (max (4^q) (max (4^V) (4^(10^8)))))

lemma pulse_exponent : exponent = 200000 := rfl

private lemma log_four_ge (n : ℕ) {x : ℝ} (h : ((4^n:ℕ):ℝ) ≤ x) :
    (n:ℝ) ≤ Real.log x := by
  have hle : 1 ≤ Real.log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  refine le_trans ?_ (Real.log_le_log (by positivity) h)
  rw [Real.log_pow]
  exact le_mul_of_one_le_right (by positivity) hle

open Build

private lemma branch_eq {q n : ℕ} {p : Params q} {E : Type}
    {x : E → Fan.PulseCode.Sector p.count n (Duo K)}
    {z : E → Fan.PulseCode.Side p.count n (Duo K)} {b : Branch p n E (Duo K)}
    (h : DisplaysBranch x z b) (e : E) :
    (Fan.IntegerPad.Pass.entries Fan.PulseCode.vector (x e),
      (Fan.PulseCode.printed (z e)).2) = Fan.PulseCode.branch b e := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact funext fun i => funext fun l => congrArg (Fan.PulseCode.chart K) (h.1 e i l).symm
  · exact funext fun i => funext fun l => congrArg (Fan.PulseCode.chart K) (h.2.1 e i l).symm
  · exact funext fun ij => funext fun k => funext fun l =>
      congrArg (Fan.PulseCode.chart K) (h.2.2 e ij.1 ij.2 k l).symm

/-- The only circuit instance used at the chosen digit. -/
private theorem buildPulse {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
    {d : Digit s} {p : Params Q.q} (hp : Tuned Q p d) {U : ℕ} (hU : widthCoordCost K ≤ U)
    (hc : (Fan.fieldCut K U : ℝ) ≤ p.B) (hr : Room p)
    (n : ℕ) : ∃ r : Realization Q p n, ExactSites.Surface r.setup.walls ∧
      Fan.PulseCode.coded (Digit.scaleN s.m s.N d.j d.pad.val) r := by
  let S := Initial.start p n
  let ctrl := Initial.ctrl (q:=Q.q) (n:=n)
  let Y := Initial.input (n:=n) Q
  have wy : Narrow Y (Real.log p.B) :=
    fun l e ↦ ⟨(Initial.width_fst Q l e).mono hp.input, (Initial.width_snd Q l e).mono hp.input⟩
  have eqB : (d.sizeQ : ℝ) = p.B := d.cast_size.trans hp.B.symm
  have eB := d.scaleN_real.trans eqB
  obtain ⟨W, tk, surface⟩ := toolkit hr eB hU hc
  let B := Digit.scaleN s.m s.N d.j d.pad.val
  let s : Setup p S.view n (Duo K) :=
    ⟨W, ctrl, Y, Initial.holds_ctrl p n, Initial.held_input n Q p⟩
  have w : Width p s.Y 1 := .start hr wy
  let d := p.k - 1
  have hk := p.k_ge
  have hd : d < p.k := by omega
  have de : d + 1 = p.k := by omega
  -- Through degree k−1; then a final multiplication.
  have run : CanRun B s d := Toolkit.iterate tk eB w (by omega) hd.le
  have ending : CanEnd B s d := Toolkit.advance tk eB (by omega) hd run
  obtain ⟨T, f, hf, ar, har, program⟩ := ending
  obtain ⟨-, wr, u, v, b, run', hb, e, n₁, n₂, worked⟩ := har T (.id T)
  refine ⟨⟨T, f, hf.mono ?_, later s f, rfl, rfl, b, ⟨u, _, v, run', hb⟩, ?_, n₁, n₂⟩, surface, ?_⟩
  · refine le_trans ?_ (fee_total p n)
    rw [← de]
    exact output_cost (by omega)
  · rw [de] at e
    rw [← e] at wr
    exact (wr.mono (by omega)).finish
  · exact Fan.PulseCode.project (b:=B) (k:=p.k) (f:=f) (z:=ar) (values:=Fan.PulseCode.report b) program (fun a =>
      Prod.ext (branch_eq worked.1 a) (branch_eq worked.2 a))

variable {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
  {U V : ℕ}

theorem realizeAt (hq : 10 ^ 6 ≤ Q.q) (hU : widthCoordCost K ≤ U)
    (hV : Initial.height Q ≤ V) (hb : V ≤ s.b) (d : Digit s)
    (h : (pulseCut K Q.q U V:ℝ) ≤ d.R) :
    ∃ p : Params Q.q, Tuned Q p d ∧ ∀ n, ∃ r : Realization Q p n, ExactSites.Surface r.setup.walls ∧
      Fan.PulseCode.coded (Digit.scaleN s.m s.N d.j d.pad.val) r := by
  unfold pulseCut at h
  simp only [Nat.cast_max,max_le_iff] at h
  obtain ⟨hc,h₁,h₂,h₃,h₄⟩ := h
  have hu : (1000:ℝ)*Q.q^2 ≤ d.R := by exact_mod_cast h₁
  have hq' : (10 : ℝ) ^ 6 ≤ Q.q := by exact_mod_cast hq
  have hR : 100 * (Q.q : ℝ) ≤ d.R := by nlinarith [hu]
  let p : Params Q.q :=
    { k := if d.low then s.m else Q.q
      B := d.R
      q_ge := Q.q_one_lt
      k_ge := by split; exact s.m_ge; exact Q.q_one_lt
      k_pow := by
        split
        · exact ⟨_, s.m_pow⟩
        · exact ⟨1, (pow_one _).symm⟩
      k_le := by
        split
        · next h =>
            rw [d.R_low h]
            exact le_self_pow₀ (by exact_mod_cast s.m_pos) (by decide)
        · linarith
      q_bound := hR
      B_ge := by linarith }
  have hp : Tuned Q p d :=
    { prime_large := hq
      B := rfl
      k := rfl
      input := hV.trans (log_four_ge V h₃)
      input_le := hV.trans (Nat.cast_le.mpr hb)
      prime_le := log_four_ge Q.q h₂
      secant := hu }
  have hr : Room p := by
    change (10:ℝ)^8 ≤ Real.log d.R
    exact_mod_cast log_four_ge (10^8) h₄
  exact ⟨p,hp,buildPulse hp hU hc hr⟩

omit [IntegralChart K] in
/-- A log-square saving pays for the single cut. No eventual choice of m occurs. -/
private theorem cutSettings {d : Digit s} {p : Params Q.q}
    (hR : (pulseCut K Q.q U V:ℝ) ≤ d.R) (hp : Tuned Q p d) (hi : ¬ d.low) :
    let B := SeedBank.splitZ s.m (p.B ^ 210)
    1 ≤ Real.log s.m ∧ (Fan.fieldCut K U:ℝ) ≤ B ∧
      p.k * Real.log p.B ^ 4 ≤ B ∧
      p.k * Real.log p.B ^ 4 + 1000 * Real.log B ≤ Real.log s.m ^ (exponent + 2) ∧
      p.B ^ 2000 * (1 / B^160) ≤ 1 / d.R := by
  intro B
  unfold pulseCut at hR
  simp only [Nat.cast_max,max_le_iff] at hR
  obtain ⟨hc,_,_,_,h₄⟩ := hR
  have big : (10:ℝ)^8 ≤ Real.log d.R := by exact_mod_cast log_four_ge (10^8) h₄
  have ub := Real.log_le_log d.R_pos d.R_upper
  rw [Real.log_pow] at ub
  have tl : 10^6 ≤ Real.log s.m := by norm_num at ub; linarith only [big,ub]
  have l1 : 1 ≤ Real.log s.m := by linarith only [tl]
  have m2 : (2:ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have m1 : (1:ℝ) ≤ s.m := by linarith only [m2]
  have m0 : (0:ℝ) < s.m := by linarith only [m2]
  have b2 : 2 ≤ p.B := by pulse_bound p
  have b1 : 1 ≤ p.B := by linarith
  have b0 : 0 < p.B := by linarith
  have bs : p.B^210 ≤ B :=
    le_trans (le_mul_of_one_le_left (by positivity) m1)
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le m1 (one_le_pow₀ b1)) (by decide))
  have low : p.B ≤ B := (le_self_pow₀ b1 (by decide : 210 ≠ 0)).trans bs
  have B0 := b0.trans_le low
  refine ⟨l1,hc.trans (hp.B.ge.trans low),?_,?_,?_⟩
  · refine le_trans ?_ bs
    calc
      _ ≤ p.B * p.B ^ 4 :=
        mul_le_mul p.k_le (pow_le_pow_left₀ (Real.log_nonneg b1) (Real.log_le_self b0.le) 4)
          (by positivity) b0.le
      _ = p.B ^ (4+1) := by rw [mul_comm, ← pow_succ]
      _ ≤ _ := pow_le_pow_right₀ b1 (by decide)
  · have large : B ≤ ((s.m:ℝ) * (s.m:ℝ)^exponent)^60 := by
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ b1 (by decide : 210 ≤ 2000)).trans hp.raw_size) m0.le) _
    refine le_trans (add_le_add (hp.raw_bank_width hi)
      (mul_le_mul_of_nonneg_left (Real.log_le_log B0 large) (by norm_num))) ?_
    rw [Real.log_pow, Real.log_mul m0.ne' (by positivity), Real.log_pow, pow_add]
    have t : Real.log s.m ≤ Real.log s.m ^ exponent := le_self_pow₀ l1 exponent_pos.ne'
    have h : 60000 * (1 + (exponent:ℝ)) + 1 ≤ Real.log s.m ^ 2 := by
      have z := pow_le_pow_left₀ (by norm_num) tl 2
      rw [pulse_exponent]; norm_num; linarith only [z]
    have paid := mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans l1) exponent)
    push_cast
    linarith only [paid,mul_le_mul_of_nonneg_left t
      (show 0 ≤ 60000 * (1 + (exponent:ℝ)) by positivity)]
  · rw [← hp.B, ← mul_div_assoc, div_le_div_iff₀ (by positivity) b0, one_mul, mul_one]
    calc
      _ = p.B^(2000+1) := by rw [← pow_succ]
      _ ≤ (p.B^210)^160 := by rw [← pow_mul]; exact pow_le_pow_right₀ b1 (by decide)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) bs _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
