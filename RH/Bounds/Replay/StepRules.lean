module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Algebra.Order.Floor.Ring
public import RH.Prices.Places.Projection.Live
public import RH.Tensor.Layout.Geometry

/-! These receipt lines contain no valuations and no unknown price. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified.Ceiling.Replay
open PriceDescent

abbrev Row (F : Type) [Field F] := Live F Plane

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified.Ceiling.Replay
end
