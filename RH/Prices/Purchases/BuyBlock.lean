module
import Mathlib.Data.Fin.Tuple.Sort
public import RH.Prices.Purchases.BuyReject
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
public import RH.Prices.Height.Request
public import RH.Prices.Height.Reserve
public import RH.Prices.Height.Boundary
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open scoped Classical Pointwise
namespace ShortFit.Batch
variable {K S T : Type} [Field K]

variable {s : Obj K S}

def block (hs : s ≠ 0) (m : ℕ) (C : Menu K S) :=
  Menu.single s hs * repeatRows C m

end ShortFit.Batch
end
