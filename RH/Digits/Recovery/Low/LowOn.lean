module
public import RH.Coefficients.FiniteCuts.Tables.Middle
public import RH.Digits.Recovery.Signals.InitialRows
import RH.Tactics.Pulse
import RH.Digits.Arithmetic.Residue
import RH.Digits.Comparison.Charge
public import RH.Digits.Recovery.Circuits.Digits
import all RH.Digits.Recovery.Depth.Low

/-! The low digit needs no directions beyond the two axes. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open NumberField Primes Propagate FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K]

namespace Realization
variable {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s}

/-- The original low row, scalar and band supply one plan for every place. -/
theorem early_certificate (r : Realization Q p n) (h : Tuned Q p d) (hl : d.low) :
    Activation.LowSensors.middle (Q:=Q) s r.T.view (r.lows s) (r.z d) := by
  classical
  let := Fintype.ofFinite r.T.E
  let : Encodable r.T.E := Encodable.ofEquiv _ (Fintype.equivFin r.T.E)
  have hb := (h.B_low hl).ge
  have bound : 3 * (s.m:ℝ)^103 ≤ p.B^8 := by pulse_bound p [s.m_ge,hb]
  have vel : ∀ j, (p.k : ℝ) ≤ ((r.lows s) j).v := by
    intro j
    change (p.k : ℝ) ≤ 10 * p.k
    linarith [Nat.cast_nonneg (α := ℝ) p.k]
  have band : ∀ i (x : ℝ), x * p.k ∈ s.L.carrier → x ∈ ((r.lows s) i).S.carrier := by
    intro _ x hx
    exact (Band.mem_carrier_div _ (by exact_mod_cast p.k_pos)).mpr (by rw [mul_comm]; exact hx)
  let data : Early.Input r.setup s :=
    ⟨h.k_low hl,bound,r.lows s,r.lows_copy s,vel,band⟩
  intro _ res v hv
  exact early_middle r.pulse (Q.step (d.j - p.k)) data res v hv

end Realization

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
