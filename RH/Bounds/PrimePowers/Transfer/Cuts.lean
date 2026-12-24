module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Approximation.Basic
public import RH.Coefficients.Bose.Signal

/-! A line with the origin in the strict lower half-plane. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
structure Cut where
  u : Plane
  b : ℝ
  pos : 0 < b

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
