import RH.Digits.Corrections.Terminal.LinkRead

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
open Fan.IntegerPad Arithmetic DigitLabels Resonance Primes NumberField Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Upgrade DigitSum Certified Certified.Watch PriceDescent.Window Filter Fan.PulseCode
variable {Ω : Type*} {G : Filter Ω} {F : Subfield ℂ}
variable [IntegralChart ℚ]
  {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa} {n : ℕ}
  {J : Ice G (ZMod Q.q)}

theorem entry_ok (Z : Kit F) (natural : NaturalDigits Q)
    (price : PriceAt Q J) (hq : 1000000 ≤ Q.q) {U V : ℕ} (hU : widthCoordCost ℚ ≤ U)
    (hV : Initial.height Q ≤ V) (s : Scale Q.q sa)
    (hb : clockCut Q U V sa.J ≤ s.b)
    (t : Digit s) (hR : (pulseCut ℚ Q.q U V:ℝ) ≤ t.R) (ht : ¬ t.low)
    (n : ℕ) (hn : 0 < n) (step : ReadStep Q J) (fee : DigitFee t n J)
    {B : ℕ} (width : B = jobWidth Q.q (Module.finrank ℚ ℚ) V (exponent+2)
      (max Q.h (Fan.fieldCut ℚ U)) s.m)
    (e : Tree B (4*s.m*B)) (he : Common Q.q s.m B e) :
    let b := Digit.scaleN s.m s.N t.j t.pad.val
    (entry Q.q s.m b t.j s.b n B e).Covers Z Q (D (exponent+2)) t J := by
  obtain ⟨b,eqB,field,scale,seed,cheap,paid,sent,spec⟩ :=
    issued_high Z J price hq hU hV s hb t hR ht n hn
  have eb : B = b.p.B := width.trans eqB.symm
  clear width
  subst B
  rw [SeedBank.fromDigit,NumericPulse.explicit_seed natural] at sent
  exact compiled_ok Z natural hq hU hV t ht hR b field scale seed cheap paid _ sent spec
    e (Common.use (p := b.p) he) step fee t.scaleN_ok

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
