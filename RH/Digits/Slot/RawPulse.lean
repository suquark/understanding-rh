import RH.Digits.Slot.RawCollect
import RH.Digits.Recovery.Low.PairedPulse

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open Certified Certified.Watch Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation.LowSensors Observation DigitSum
open PriceDescent.Window Thermal.Witness Resonance
open ResidueGrowth

variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K]
  {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa}
  {J : Ice G (ZMod Q.q)} {plan : Plan} {r : ReadFrame} {D n : ℕ}

namespace ResidueGrowth.Ordinary

attribute [local instance] rationalChart

omit [NumberField K] in
theorem low_run (Z : Kit K) (Q : DigitPrime ℚ) (J : Ice G (ZMod Q.q))
    (hq : Q.q = q) (hv : Initial.height Q ≤ (43:ℕ)) (digits : NaturalDigits Q)
    (s : Scale Q.q sa) (hb : 43 ≤ s.b) (h : shift < s.m) (i : Fin (s.N-s.m))
    (early : (position s h i).low)
    (n : ℕ) (hn : 0 < n) (price : PriceAt Q J) (step : ReadStep Q J)
    (fee : DigitFee (position s h i) n J) :
    (lowAdd n (pulse Q.q s.m s.N i)).Covers Z Q digitExponent (position s h i) J := by
  obtain ⟨p,tuned,ready⟩ := tuned_at hq hv hb h i
  obtain ⟨r,_,program⟩ := ready n
  obtain ⟨v,row⟩ := NumericPulse.issued tuned (position s h i).scaleN_ok program
  obtain ⟨u,listed⟩ := low_ok digits tuned program
  have digit := r.finiteDigit tuned early row
    (J:=J) (fun paid => price hn (Initial.destinations p) paid tuned r)
  have cheap := (Direct.WindowCost.pulse_price Z J tuned r).mono
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by norm_num : (1:ℝ) ≤ 4) (position s h i).R_pos.le) (Nat.cast_nonneg n))
  exact Addend.of_matched u (lowJob n (pulse Q.q s.m s.N i)) listed (digit.mono (show exponent ≤ digitExponent by decide)) cheap step fee

end ResidueGrowth.Ordinary
end
