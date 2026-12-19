module
public import Mathlib.Analysis.Real.Sqrt

/-! The common rate in the pulse estimate and the charge for a reflected point. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

def mirrorRate : ℝ := (Real.sqrt 2 - 1) / 2

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
