import RH.Primes.Grid.RationalStart

namespace ResidueGrowth.Ordinary
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Activation.High Primes DigitSum Resonance Clock.Upgrade

theorem field_value [IntegralChart ℚ] : Fan.fieldCut ℚ (coordBits ℚ) = 10000 := by
  unfold Fan.fieldCut
  rw [Module.finrank_self,Nat.card_fin]
  change max 10000 (max 1 (max (4^2) (6*2+1))) = (10000:ℕ)
  decide

theorem clock_ok [IntegralChart ℚ] (Q : DigitPrime ℚ) (hq : Q.q = q) (hh : Q.h = 1) (J : ℕ) :
    clockCut Q (coordBits ℚ) 43 J = max 43 (2^clockBits J) := by
  rw [clockCut,Module.finrank_self,field_value,hh,hq]
  rfl

end ResidueGrowth.Ordinary
