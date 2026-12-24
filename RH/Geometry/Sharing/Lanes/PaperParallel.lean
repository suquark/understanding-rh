-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Geometry.Sharing.Bounds.PaperBose
public import RH.Coefficients.Masks.Embedding
public import RH.Coefficients.Masks.Reindex
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Graded Panel
variable {K : Subfield ℂ} [NumberField K] {R L : Type} [CommRing R] [Finite L]
    (Z : Kit K) (j : R →+* K) (t : ℝ)

attribute [local implicit_reducible] addRows addTaps mask masks

def Upper (L : Type) [Finite L] : Prop :=
  ∀ {X : Type} [Finite X] (T : Bose R L X) (A : Mask) {z : Signal R L X} {g : PL},
    T.Read z g → A.profile 0 < g 0 →
      (T.mask A z).reader t Z j ≤ T.reader t Z j +
        value (plus Z) (A.dummy t + quote t (A.profile - g)⁺)

omit [Finite L] in
theorem rename_tap {X Y : Type} (A : Mask) (e : X → Y) (u : A.Y → X)
    (z : Signal R L X) (k : A.Tap) :
    Signal.rename e (A.tapSig u z k) =
      A.tapSig (e ∘ u) (Signal.rename e z) k := by
  cases k <;> simp [Mask.tapSig,Function.comp_def]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
