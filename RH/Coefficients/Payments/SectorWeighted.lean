module
public import RH.Bounds.PrimePowers.Balance.SectorDominance
public import RH.Coefficients.Payments.SectorScalar
public import RH.Coefficients.Budgets.PhaseRates

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

variable {B : Type} [Field B]

/-- The weight w is a tuple of formal power series. Renaming rows
renames the variables in these series by the same bijection. -/
structure WRead (G : Filter Ω) (R B L : Type) [CommRing R] [Field B] where
  run {X : Type} [Finite X] (U : Bose R L X) (w : BoseWeight B L X) : Panel G
  equiv {X Y : Type} [Finite X] [Finite Y] (T : Bose R L X) (U : Bose R L Y)
    (e : X ≃ Y) (g : T.I ≃ U.I) (hl : T.label = U.label)
    (hr : ∀ x, U.row (e x) = T.row x)
    (ht : ∀ i, U.loc (g i) = T.loc i)
    (hk : ∀ i, Signal.rename e (T.tap i) = U.tap (g i))
    (w : BoseWeight B L X) : run T w = run U (BoseWeight.rename e w)

variable (F : WRead G R B L)

def WRead.plain : Readout G R L where
  run U := F.run U 1
  equiv T U e g hl hr ht hk := by
    simpa only [map_one] using F.equiv T U e g hl hr ht hk 1

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
