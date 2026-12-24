module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Sharing.Lanes.PaperJoint
public import RH.Prices.Views.Restrictions
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)

variable {X Y : Type} [Finite X] [Finite Y] {V : View Plane X} {W : View Plane Y}

lemma qraw {L : Layout Plane X} {N : Layout Plane Y} {T : X → K} {U : Y → K}
    (h : L.Res T N U) :
    ∀ᶠ u in plus Z, u.H (Raw.of N U).obj ≤ u.H (Raw.of L T).obj :=
  qres Z (Obj.res_obj.mpr h)
end Certified.RationalRead.LocalBound.FiniteDemand
end
