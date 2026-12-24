-- Modified for the binary construction. See NOTICE.
module
public import RH.Certificates.Sheet.CertifiedStage

/-! Read the clipped global column and the local columns of a printed certificate. -/

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget
open Certified.RationalRead
namespace ExactPrice.RationalOnly

open Issue Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace Certificate

def answer (n : GroundInput) (l : List Amount) (i : Issue.Reading) : Amount :=
  if globalBit i then Amount.zero.larger (fetch n l i) else fetch n l i

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) {Z : Kit K}
open scoped Classical

theorem answer_ok (n : GroundInput) (l : List Amount) :
    read (answer n l) = Algebraic.columns (response (decodeAt w n l)) ∘ Issue.decode w := by
  funext i
  rw [read_clip,Function.comp_apply,Test.clip,bit,read,answer,fetch_ok w]
  split
  · rw [Amount.val_larger,Amount.val_zero,read]
  · rfl

end Certificate
end ExactPrice.RationalOnly
end
