import RH.Digits.Arithmetic.RatBlock
import RH.Digits.Recovery.Low.LowOn

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Initial
open NumberField Primes

variable {Q : DigitPrime ℚ} {p : Params Q.q} {n : ℕ}

theorem pairZ_ok (h : NaturalDigits Q) (l : Fin n) (e : Labels Q.q n) :
    pairZ l e = Prod.map Rat.integerIndex Rat.integerIndex (input Q l e) := by
  have pad (x : ZMod Q.q) : Rat.integerIndex (Q.repOne x) = (x.val : ℤ) := h.pad x
  simp only [input, pairZ,Prod.map_apply, map_add,map_mul, pad,DigitPrime.α,map_natCast]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Initial
