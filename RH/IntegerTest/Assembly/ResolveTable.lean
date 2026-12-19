import RH.IntegerTest.Assembly.ResolveBounds

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Envelope Unified Setting FiniteRows Unified.Observation Thermal.Witness
open DigitSum Resonance
open ResidueGrowth
namespace ResidueGrowth.Ordinary

variable {K : Subfield ℂ} [NumberField K] [PrimeBase K] (Z : Kit K)
  (i : ℚ →+* K) (w : ℚ ≃+* K) {Ω : Type*} {G : Filter Ω}
  {Q : DigitPrime ℚ} {sa : ScaleParams} {A n : ℕ}
attribute [local instance] rationalChart

theorem produced (Q : DigitPrime ℚ) (hq : Q.q = q)
    (hh : Q.h = 1) (hv : Initial.height Q ≤ (43:ℕ)) (digits : NaturalDigits Q)
    (s : Scale Q.q sa) (P : Paired Z (ints i) Q.res G)
    (hb : s.b = base sa.J A) [NeZero n]
    (e : Expression sa.J A) (he : CorrectFor sa.J A e) (fee : DigitNeeds s shift n P.sheet) :
    (printed sa.J A n e).Collected Z i Q P s (100*digitExponent+3) pad := by
  have hi := high_run Z Q P.sheet hq hh hv digits s hb n (NeZero.pos n) fee e he
  have supplied := verified Z Q P.sheet hq hv digits s hb n (NeZero.pos n)
    (rows_price Q _) (single_read Q _) fee _ hi
  exact collected Z i Q hq hh hv digits s P hb n (route sa.J A n e) supplied

end ResidueGrowth.Ordinary
end
