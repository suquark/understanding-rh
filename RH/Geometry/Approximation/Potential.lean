module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open Real
/-- Expected hinge at threshold. -/
@[expose] public def potential (t x : ℝ) : ℝ := -log (1 - exp (-(x / t)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
