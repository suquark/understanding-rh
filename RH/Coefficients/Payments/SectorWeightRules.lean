module
public import RH.Coefficients.Payments.SectorWeighted

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

variable {B : Type} [Field B] {p : ℕ} {D : LocalData R B p} {t : ℝ}

namespace Comparison
variable (F : WRead G R B L)
def WeightLower (t : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] (U : Bose R L X) (w : BoseWeight B L X)
    (A : Mask) (z : Signal R L X),
    F.run U w + value G (A.dummy t) ≤ F.run (U.mask A z) (BoseWeight.rename Sum.inl w)

def WeightFree (t : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] (U : Bose R L X) (w : BoseWeight B L X)
    (A : Mask) {z : Signal R L X} {g : PL},
    U.Read z g → A.profile 0 < g 0 → A.profile ≤ g →
      F.run (U.mask A z) (BoseWeight.rename Sum.inl w) ≤ F.run U w + value G (A.dummy t)

theorem WeightLower.plain (lo : WeightLower F t) : Lower F.plain t := by
  intro _ _ U A z
  simpa only [WRead.plain,map_one] using lo U 1 A z

theorem WeightFree.plain (hi : WeightFree F t) : Free F.plain t := by
  intro _ _ U A z g hr ht h
  simpa only [WRead.plain,map_one] using hi U 1 A hr ht h

end Comparison
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
