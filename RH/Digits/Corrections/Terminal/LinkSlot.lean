import RH.Digits.Corrections.Terminal.LinkEntry
import RH.Digits.Slot.RawBridge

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

def laters {q' : ℕ} [NeZero q'] {m B : ℕ} (u n : ℕ) (e : Tree B (4*m*B))
    (c : Slot q') : Addend n :=
  Clock.Terminal.entry q' m c.B c.j u n B e

theorem same_later {q' m M u v B n : ℕ} [NeZero q'] (hq : q' = q)
    (hm : m = M) (hv : u = v) (c : Slot q')
    (e : Tree B (4*M*B)) (he : Common q M B e) :
    ∃ e' : Tree B (4*m*B), Common q' m B e' ∧
      laters v n e (atPrime c) = laters u n e' c := by
  subst q' M v
  exact ⟨e,he,rfl⟩

theorem clock_values (Q : DigitPrime ℚ) (hq : Q.q = q) (hh : Q.h = 1)
    (s : Scale Q.q sa) {A : ℕ} (hb : s.b = base sa.J A) :
    clockCut Q (coordBits ℚ) 43 sa.J ≤ s.b ∧
      clockWidth q (length sa.J A) =
        jobWidth Q.q (Module.finrank ℚ ℚ) 43 (exponent+2)
          (max Q.h (Fan.fieldCut ℚ (coordBits ℚ))) s.m := by
  refine ⟨clock_bound Q hq hh s hb,?_⟩
  rw [Module.finrank_self,hh,field_value,(extent s hb).1,hq]
  rfl

end ResidueGrowth.Ordinary
end
