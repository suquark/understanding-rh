import RH.Digits.Corrections.Terminal.LinkHigh

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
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
open Clock.Upgrade Clock.Arithmetic
attribute [local instance] rationalChart mainQ

variable {j A : ℕ}
def route (j A n : ℕ) (e : Expression j A) : Slot q → Addend n :=
  dispatch n (laters (base j A) n e)

def printed (j A n : ℕ) (e : Expression j A) : Packed n :=
  pack j A n (route j A n e)

end ResidueGrowth.Ordinary
end
