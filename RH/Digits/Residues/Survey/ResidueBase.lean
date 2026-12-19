module
public import RH.Certificates.Detection.RationalDetector

/-! Old variables use the order and the clipping of the ground price list. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue
open RationalOnly Issue

namespace Claim
abbrev entry := Certificate.answer

noncomputable section
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)
def old (u : Unified.Row K) := Algebraic.columns u ∘ Issue.decode w

theorem read_entry (n : GroundInput) (l : List Amount) :
    read (entry n l) = old w (response (Certificate.decodeAt w n l)) :=
  Certificate.answer_ok w n l

end
end Claim
end ExactPrice.Residue
end
