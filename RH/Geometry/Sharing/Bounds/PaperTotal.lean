-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Geometry.Sharing.Bounds.PaperBinary

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real
open scoped Classical
namespace Certified.Watch
variable {K : Type} [Field K] (Z : Kit K)

namespace Width

open Flat.Cap in
lemma nonnegative (s : Finset Plane) : 0 ≤ Flat.width s := by
  rcases s.eq_empty_or_nonempty with e|⟨x,hx⟩
  · rw [e,empty_width]
  have h : Flat.width {x,x} ≤ Flat.width s := by
    apply (planar _).compare (planar _)
    intro g
    simpa [support_one] using le_support hx g
  simpa only [width_pair,dist_self] using h

end Width
end Certified.Watch
end
