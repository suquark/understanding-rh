module
public import RH.Digits.Recovery.Low.PairedDigit
public import RH.Bounds.Cold.IceCuts

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes NumberField OAI.NumberTheory.Transcendence.Tensor Filter PriceDescent.Window
variable {Ω : Type*} {G : Filter Ω}
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

namespace Resonance
open Reflection.Mirror Birth Certified Certified.Watch
def PriceAt (Q : DigitPrime K) (J : Ice G (ZMod Q.q)) : Prop :=
  ∀ {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {n : ℕ} {p : Params Q.q},
  0 < n → ∀ D : Finset Plane, DigitFee d n J → Tuned Q p d →
  ∀ r : Realization Q p n, J.balance Q d (r.star D) r.o
     (fun u => J.center r.T.view u + n*Initial.toll p D) (n*(2/d.R))

def WithPair {B : Type} [Field B] (Z : Kit B)
    (Q : DigitPrime K) (C : ℕ) {sa : ScaleParams} {s : Scale Q.q sa} (d : Digit s)
    (n : ℕ) (J : Ice G (ZMod Q.q)) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
      (ι : Type) (_ : Fintype ι)
      (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
    FiniteDigit Q C d V lows o z J ∧
    Direct.WindowCost.extraCost Z J V (n * (4 / d.R))
end Resonance

namespace Activation.LowSensors
variable {Q : DigitPrime K} {s : Scale Q.q sa}
    {E ι : Type} [Fintype ι] {V : View Plane E}
    {a : ι → Low Q E} {n : ℕ}
lemma from_finite [Finite E] {C : ℕ} {d : Digit s} {o z : Fin n → E → 𝓞 K}
    {J : Ice G (ZMod Q.q)} (digit : FiniteDigit Q C d V a o z J) :
    middle (Q:=Q) s V a z := by
  exact digit.tag

end Activation.LowSensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
