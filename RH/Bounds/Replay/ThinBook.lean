module
public import RH.Bounds.Upper.DemandScale
public import RH.Bounds.Replay.StepRules
public import RH.Prices.Places.Projection.Live
public import RH.Tensor.Layout.Geometry

/-! These receipt lines contain no valuations and no unknown price. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified.Ceiling.Replay.Thin
open PriceDescent Certified.RationalRead.LocalBound.FiniteDemand.Visit

variable {F X : Type} [Field F] [Finite X]

def area (L : Layout Plane X) : ℝ :=
  sumDist L.finite_supp.toFinset * Real.log (Nat.card X)

def line (F : Type) [Field F] (a b : Plane) (I : Type) [Finite I] [Nonempty I] : Row F :=
  Live.of (Layout.wire a b I) (wire I F) (Raw.obj_ne.mp (Raw.edge_ne F a b I))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified.Ceiling.Replay.Thin
end
