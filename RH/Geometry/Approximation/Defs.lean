module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Price
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public noncomputable section
open Real
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

/-- For positive t and r, multiply the kernel by 2πr to obtain the negative
derivative in r of 1/(4t² sinh²(r/(2t))). -/
def kernel (t r : ℝ) : ℝ :=
  cosh (r / (2 * t)) / (8 * π * t ^ 3 * r * sinh (r / (2 * t)) ^ 3)

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
