module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Derivation.Control
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open scoped Classical Pointwise
namespace Certified.Kit
variable {K S I : Type} [Field K] [Fintype S] [Fintype I] {B : Kit K}

abbrev Requests (B : Kit K) (S : Type) [Fintype S] := Batch (B.rules S)

end Certified.Kit
