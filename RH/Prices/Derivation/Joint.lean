module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import Mathlib.Analysis.Normed.Affine.AddTorsor
public import RH.Prices.Derivation.Global
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open Set
open scoped Classical
namespace Certified.Kit
variable {K S T : Type} [Field K] {B : Kit K}

/-- The joint tensor is fixed before the sites, precision or a threshold
are chosen. A zero component contributes the multiplicative unit. -/
def bundle {I : Type*} [Fintype I] (X : I → Obj K Plane) :=
  ∏ i, Check.liveFactor (X i)

def halfOf (x : Obj K Plane) := Obj.map ((1/2:ℝ) • ·) x

end Certified.Kit
