module
public import RH.Bounds.Choices.PeakJoint

/-! For every sufficiently large k, no finite prefix forces a high row. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures.Peak
open RationalOnly Issue Residue CommonRow

def Excludes (P : Plan) : Prop :=
  ∀ᶠ k in atTop, ∀ B N, exclude (leftFail P.left (P.rows k B)) (prefixAt N) ≠ true

end ExactPrice.Temperatures.Peak
end
