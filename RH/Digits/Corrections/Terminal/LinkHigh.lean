import RH.Digits.Corrections.Terminal.LinkSlot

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
open Clock.Upgrade Clock.Arithmetic
attribute [local instance] rationalChart mainQ

abbrev Expression (j A : ℕ) :=
  Tree (clockWidth q (length j A)) (4*length j A*clockWidth q (length j A))

def CorrectFor (j A : ℕ) (e : Expression j A) : Prop :=
  Common q (length j A) (clockWidth q (length j A)) e

omit [NumberField K] in
theorem high_run (Z : Kit K) (Q : DigitPrime ℚ) (J : Ice G (ZMod Q.q))
    (hq : Q.q = q) (hh : Q.h = 1) (hv : Initial.height Q ≤ (43:ℕ))
    (digits : NaturalDigits Q) (s : Scale Q.q sa) {A : ℕ} (hb : s.b = base sa.J A)
    (n : ℕ) (hn : 0 < n) (fee : DigitNeeds s shift n J)
    (e : Expression sa.J A) (he : CorrectFor sa.J A e) :
    Late Z Q s J n (laters (base sa.J A) n e) := by
  have huge : 1000000 ≤ Q.q := by rw [hq]; decide
  obtain ⟨cut,width⟩ := clock_values Q hq hh s hb
  intro h i ht
  obtain ⟨e',he',same⟩ := same_later (n:=n) hq (extent s hb).1 hb
    (pulse Q.q s.m s.N i) e he
  rw [same]
  let t := position s h i
  exact Clock.Terminal.entry_ok Z digits (rows_price Q J) huge (le_refl (widthCoordCost ℚ))
    hv s cut t (enough_at hq t rfl) ht n hn (single_read Q J) (fee t rfl) width e' he'

end ResidueGrowth.Ordinary
end
