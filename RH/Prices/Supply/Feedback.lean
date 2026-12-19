module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Supply.Quick
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Checked
open Tensor TensorPrice Cube Panel
open scoped Classical
variable {K S I B X : Type} [Field K]

def comparisons (w : Cube.Checked.Outline K) :=
  Panel.rows (fun i j => dist (w.b i) (w.b j)) w.window.pairs w.window.caps

/-- The two menus use only the anchor, the integer charge,
and the list obtained by rounding each comparison at the common scale. -/
def sheetRows (w : Cube.Checked.Outline K) (j : ℕ) : Menu K w.B × Menu K w.B × Menu K w.B :=
  let A := Menu.single (Raw.edge K w.start w.stop (Fin 2)).obj (Raw.edge_ne _ _ _ _)
  let out := outputs A j w.C w.window.scale w.window.pairs.length ((comparisons w).map (capRow w.window.scale))
  let Z := Menu.single w.pins w.live
  (out.1 * Z,out.2.1,out.2.2 * Z)

def sheet (w : Cube.Checked.Outline K) (j : ℕ) : Menu K w.B × Menu K w.B :=
  ((sheetRows w j).1,(sheetRows w j).2.2)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Checked
