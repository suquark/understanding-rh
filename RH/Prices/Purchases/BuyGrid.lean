module
public import RH.Prices.Purchases.BuyBlock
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
variable {k m : ℕ}

/-- Least allowed grid side minus one. The three charges are the target
precision, the integral rows and the binary labels on the grid. -/
def depth (k m T s C b : ℕ) :=
  (4*k*T + 2*s + m*(2*C+b) - 1) / (2*m*T)

lemma depth_room {T u v b N : ℕ} (hm : 0 < m) (hT : 0 < T)
    (nd : depth k m T u v b < N) :
    2*(k:ℝ) + (u/(T:ℝ) + m*(v/(T:ℝ))) + m*((b:ℝ)*((1/2:ℝ)/T) - N) ≤ 0 := by
  have h := (Nat.div_lt_iff_lt_mul (show 0 < 2*m*T by positivity)).mp nd
  have h' : 4*k*T + 2*u + m*(2*v+b) ≤ N*(2*m*T) := by omega
  have hr : 4*(k:ℝ)*T + 2*u + m*(2*(v:ℝ)+b) ≤ (N:ℝ)*(2*m*T) := by exact_mod_cast h'
  field_simp
  linarith only [hr]

end ShortFit.Batch
end
