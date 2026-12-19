module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Supply.Trigger
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight TensorHeight.Panel
open TensorHeight.Checked Cube
open scoped Classical
namespace Certified
variable {K S I : Type} [Field K] {C : Rules K S}

variable [Fintype I]

/-- The original scaled reference map. This calculation does not use
a homogeneity assumption for dilations of the price. -/
def sites (c : Cube.Checked.HeldCase K I) (r : Batch) (i : Boundary I r) :=
  r.h • refPos r c.v i

end Certified
