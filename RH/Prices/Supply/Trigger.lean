module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Supply.Feedback
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight TensorHeight.Panel
open TensorHeight.Checked
open scoped Classical
namespace Certified
variable {K S I : Type} [Field K] {C : Rules K S}

def anchor (w : Cube.Checked.Outline K) :=
  Menu.single (Raw.edge K w.start w.stop (Fin 2)).obj (Raw.edge_ne _ _ _ _)

def signed (w : Cube.Checked.Outline K) :=
  (comparisons w).map (capRow w.window.scale)

end Certified
