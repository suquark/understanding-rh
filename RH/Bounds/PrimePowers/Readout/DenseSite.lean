import RH.Geometry.Width.Axis

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- All bits of the final integer are recovered at this fixed point. -/
def outputSite : Plane := (1 / 16 : ℝ) • axis

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
