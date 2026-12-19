module
public import RH.Certificates.Commands.CodeCover
public import RH.Certificates.Tables.PageRule

/-! Exact rational tests for the non-row part of GridLaw. A geometric
edge has two labels. A local product test uses three labels instead. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget
namespace Certified.RationalRead
variable {K : Subfield ℂ} (w : ℚ ≃+* K)

lemma live_obj (c : RawCode) : live c.coeff = true ↔ c.obj w ≠ 0 := by
  rw [live_iff w,RawCode.obj,Raw.obj_ne]
  rfl

end Certified.RationalRead
end
