module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Price

/-!
# Mirror geometry

Geometric data of ERH manuscript Theorem `t:mirrorbound`.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- The first page contains the origin and two specified points.
The common sites include an interval of the horizontal axis in their convex hull. -/
structure MirrorData (T w : ℝ) (B S : Finset Plane) : Prop where
  one_le : 1 ≤ T
  wide : 1 < w
  reach : T ≤ w
  origin : 0 ∈ B
  bottom : !₂[-w*T,-w] ∈ B
  top : !₂[w,w] ∈ B
  lower : ∀ x ∈ S, x 1 ≤ 0
  axis : ∃ a b : ℝ, a ≤ -T ∧ T ≤ b ∧ !₂[a,0] ∈ S ∧ !₂[b,0] ∈ S

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
