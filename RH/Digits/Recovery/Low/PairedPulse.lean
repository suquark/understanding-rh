module
public import RH.Digits.Recovery.High.TurnHigh
import all RH.Digits.Recovery.Signals.PulseAt
import all RH.Digits.Recovery.Depth.Low
import all RH.Digits.Recovery.Circuits.Pulse
import all RH.Digits.Recovery.Circuits.Digits
import RH.Digits.Arithmetic.Width
import RH.Digits.Arithmetic.Residue
import RH.Digits.Comparison.Charge
import RH.Digits.Recovery.Circuits.Square
import RH.Digits.Recovery.Circuits.CircuitOps
import RH.Tactics.Pulse
import RH.Digits.Labels.CenteredPrice
import RH.Digits.Recovery.Splitting.Tree
import RH.Digits.Recovery.Splitting.Wall
import RH.Digits.Recovery.Splitting.Basic
import RH.Geometry.Width.Cell
import RH.Digits.Arithmetic.Defs
import RH.Digits.Labels.Holds
import RH.Digits.Recovery.Circuits.Defs
import RH.Digits.Recovery.Splitting.Binary

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Primes Reflection.Mirror Birth NumberField OAI.NumberTheory.Transcendence.Tensor
open Certified Certified.Watch PriceDescent.Window Filter
variable {K : Type} [Field K] [NumberField K]
    {F : Type} [Field F] (Z : Kit F)
variable {Ω : Type*} {G : Filter Ω}

namespace Realization
open Propagate
variable {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s}
theorem finiteDigit [IntegralChart K] {J : Ice G (ZMod Q.q)} (r : Realization Q p n) (h : Tuned Q p d)
    (hl : d.low) {job : DigitSum.RowJob r.T.E (Fin n) n} (row : DigitSum.NumericPulse.Printed d r job)
    (hp : DigitFee d n J → J.balance Q d (r.star (Initial.destinations p)) r.o
      (fun u => J.center r.T.view u + n * Initial.toll p (Initial.destinations p)) (n * (2 / d.R))) :
    FiniteDigit Q exponent d r.T.view (r.lows s) r.o (r.z d) J where
  listed := ⟨job.data,row.view⟩
  source := ⟨row.lows⟩
  low := by
    refine ((Initial.lowsOK n h hl).mono le_rfl (pow_le_pow_right₀
      (by exact_mod_cast s.m_pos) (show exponent ≤ 100*exponent by omega))).pull (f := r.f) ?_
    exact fun _ _ _ hx ↦ (r.f.map hx).1
  height l e := by
    rw [ite_eq_left hl]
    exact h.low_width hl (r.narrow l e).2
  tag := r.early_certificate h hl
  balance := by
    intro paid
    rw [r.lows_charge, r.lows_view]
    exact Ice.balance_mono (hp paid) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by norm_num) d.R_pos.le) (Nat.cast_nonneg _))
  peel l := by
    have hk : p.k ≤ d.j := by rw [h.k_low hl]; exact d.ge
    have hq := Q.low_mul hk
    refine (peel_mod r.pulse (lows := r.lows s) (fun j => ?_) (d.j + 1) ?_ hq l)
    · change 2 * (p.k : ℝ) ≤ 10 * p.k
      linarith [Nat.cast_nonneg (α := ℝ) p.k]
    · intro j
      refine ⟨Q.red (d.j + 1) ∘ Q.repOne, fun e => ?_⟩
      rw [Function.comp_apply, r.lows_residual, resid, pow_one]
      rfl

end Realization
variable [IntegralChart K]

def SeedBank.fromDigit (Q : DigitPrime K) {sa : ScaleParams} {s : Scale Q.q sa}
    (d : Digit s) (n : ℕ) :=
  let b := Digit.scaleN s.m s.N d.j d.pad.val
  SeedBank.high Q.q b (2*b^380) n Q.q s.m (DigitSum.NumericPulse.seed Q n)

theorem paired_pulse (Q : DigitPrime K) (J : Ice G (ZMod Q.q)) (price : PriceAt Q J) (hq : 10^6 ≤ Q.q) {sa : ScaleParams}
    {U V : ℕ} (hU : widthCoordCost K ≤ U)
    (hV : Initial.height Q ≤ V) (s : Scale Q.q sa) (hb : V ≤ s.b) :
    (∀ d : Digit s, (pulseCut K Q.q U V:ℝ) ≤ d.R → d.low →
      ∀ n : ℕ, 0 < n → WithPair Z Q exponent d n J) ∧
    (∀ d : Digit s, (pulseCut K Q.q U V:ℝ) ≤ d.R → ¬ d.low →
      ∀ n : ℕ, 0 < n →
        ∃ (T : State) (o : Sig n T.E (𝓞 K)),
          PairSeedOn Q (exponent+2) d T.view o J ∧
          Direct.WindowCost.extraCost Z J T.view (n*(3/d.R)) ∧
          ∃ bank : SeedBank K n T.E, bank.M = d.R^210 ∧
            bank.Seen Q.q s.m (exponent+2) T.view o ∧
            (SeedBank.fromDigit Q d n).receipt T.view o bank) := by
  constructor
  · intro d hd hl
    obtain ⟨p,h,hp⟩ := realizeAt hq hU hV hb d hd
    intro n hn
    obtain ⟨r,_,program⟩ := hp n
    obtain ⟨u,row⟩ := DigitSum.NumericPulse.issued h d.scaleN_ok program
    exact ⟨r.T.E, inferInstance, inferInstance, Fin n, inferInstance, _, _, _, _,
      r.finiteDigit h hl row (fun paid => price hn (Initial.destinations p) paid h r),
      (Direct.WindowCost.pulse_price Z J h r).mono (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by norm_num) d.R_pos.le) (Nat.cast_nonneg n))⟩
  intro d hL hd
  obtain ⟨p,h,hp⟩ := realizeAt hq hU hV hb d hL
  intro n hn
  obtain ⟨r,surface,program⟩ := hp n
  obtain ⟨T,o,seed,cost,bank,cap,seen,out⟩ := r.high_sheet Z price hU hL hd hn h surface d.scaleN_ok program
  have en := d.scaleN_real.trans (d.cast_size.trans h.B.symm)
  rw [← ExactSites.integer_count en, h.k_high hd] at out
  exact ⟨T,o,seed,cost,bank,cap,seen,out⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
