module
public import RH.Digits.Corrections.Expansion.FinishObs
public import RH.Digits.Recovery.Signals.PulseAt
import all RH.Digits.Recovery.Signals.PulseAt
public import RH.Digits.Recovery.Splitting.Tree
public import RH.Digits.Recovery.Splitting.Wall
public import RH.Digits.Recovery.Splitting.Basic
public import RH.Geometry.Width.Cell
public import RH.Digits.Arithmetic.Defs
public import RH.Digits.Labels.Holds
public import RH.Digits.Recovery.Circuits.Defs
public import RH.Digits.Recovery.Splitting.Binary

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] [IntegralChart K] {Q : DigitPrime K} {sa : ScaleParams}
/-- Base required to expand a shared high seed and charge its clock jobs. -/
@[expose] public noncomputable def clockCut (Q : DigitPrime K) (U V J : ℕ) : ℕ :=
  max V (jobCut Q.q (Module.finrank ℚ K) V (exponent+2) (max Q.h (Fan.fieldCut K U)) J)

omit [IntegralChart K] in
/-- The original precision already pays for the seed height margin. -/
private lemma margin_from {s : Scale Q.q sa} {d : Digit s} {U V : ℕ}
    (hq : 1000000 ≤ Q.q) (hV : Initial.height Q ≤ V)
    (h : (pulseCut K Q.q U V:ℝ) ≤ d.R) :
    Real.exp (Q.C+2) ≤ d.R := by
  unfold pulseCut at h
  simp only [Nat.cast_max,max_le_iff] at h
  obtain ⟨_,_,h₂,h₃,_⟩ := h
  have hq' := Resonance.log_four_ge Q.q h₂
  have hv' := Resonance.log_four_ge V h₃
  have he : (4:ℝ) ≤ Q.q := by exact_mod_cast (show 4 ≤ Q.q by omega)
  apply (Real.le_log_iff_exp_le d.R_pos).mp
  unfold Initial.height at hV
  linarith only [hV,hq',hv',he,Q.c_pos,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
