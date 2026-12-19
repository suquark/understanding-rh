module
public import RH.Tensor.Comparison.ProofTree
public import RH.Prices.Sampling.FitPull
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
public import RH.Prices.Derivation.TrialRows
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open scoped Classical Pointwise
open Filter ShortFit
namespace Certified
variable {K I : Type} [Field K] [Fintype I]

namespace LowerTest
open TensorPrice.Menu

/-- The price test asks for finitely many equations and disjunctions.
They hold together on every sufficiently refined row, even for the unused entries
whose prices are not fixed by the given observations. -/
theorem rows_lower (a : LowerTest K I) (ok : a.Allows Allowed) (p : Face K I) :
    ∀ᶠ u in p.rows, a.accepts (fun i j => u (Raw.edge K i j (Fin 2)).obj) →
      (a.value:ℝ) ≤ u a.T := by
  simpa only [one_mul,id_eq] using p.allowed_row.lower a ok zero_le_one

end LowerTest
end Certified
end
