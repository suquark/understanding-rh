module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Sampling.FitLocal
public import RH.Prices.Places.Correction.WSub
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter
open scoped Classical Pointwise
namespace ShortFit

/-- A nonempty filter of price rows satisfying the finite tests. -/
structure Face (K S : Type) [Field K] where
  rows : Filter (Obj K S → ℝ)
  live : rows.NeBot
  ok : Sheet rows id

attribute [instance] Face.live

end ShortFit
end
