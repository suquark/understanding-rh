module
public import RH.Prices.Purchases.BuyGrid
public import RH.Prices.Sampling.FitPull
public import RH.Tensor.Comparison.ProofTree
public import RH.Prices.Fit.ReceiptRows
public import RH.Prices.Sampling.FitBook
public import RH.Prices.Fit.FitFace
public import RH.Prices.Sampling.FitDraft
public import RH.Tensor.Edges.Realize
public import RH.Prices.Local.ApproxChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Log
public import RH.Geometry.Reflection.Separation.StickCross
public import RH.Geometry.Grid.Finite
public import RH.Prices.Derivation.Grid
public import RH.Prices.Height.UniformBounds
public import RH.Prices.Height.Defect
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open scoped Classical Pointwise
namespace ShortFit.Batch
open TensorHeight.Spool TensorHeight.Request Filter Cube
variable {K S B T : Type} [Field K] [NumberField K] [Rows K]

omit [NumberField K] [Rows K] in
def gridTensor (d : Device K S B) (z : Obj K S) : Obj K (B ⊕ d.X) :=
  d.scaffold.obj * ∏ i, d.place i z

omit [NumberField K] [Rows K] in
lemma grid_live (d : Device K S B) {z : Obj K S} (hz : z ≠ 0) :
    gridTensor d z ≠ 0 := by
  refine mul_ne_zero d.live (Finset.prod_ne_zero_iff.mpr ?_)
  intro i _
  simpa [Device.place] using hz

end ShortFit.Batch
end
