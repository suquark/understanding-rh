-- Modified for the binary proof. See NOTICE.
module
public import RH.Bounds.PrimePowers.Balance.SectorBack
public import RH.Coefficients.Payments.SectorIntegral
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {L : Type} {v : FinPlace ℚ}
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K) [Fintype L]
    (C : Readout G v.whole L)
    (row : Ω → Row K) (proj : Filter.map row G = plus Z)

def Returns (t : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] (T : Bose v.whole L X),
    C.run T ≤ pull row proj (T.reader t Z (i.comp v.whole.subtype))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
