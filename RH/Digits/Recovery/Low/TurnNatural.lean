import RH.Digits.Recovery.Low.TurnListed
import RH.Digits.Recovery.Signals.InitialNatural

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.PulseCode
open NumberField Resonance Primes

variable [IntegralChart ℚ] {Q : DigitPrime ℚ} {p : Params Q.q}
  {n b : ℕ} {r : Realization Q p n}

theorem read_integer (z : 𝓞 ℚ) : chartIntegral ℚ z = Rat.integerIndex z := by
  have e := congrArg Rat.integerIndex (chart_cast z)
  simpa only [map_intCast,Int.cast_id] using e

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.PulseCode
