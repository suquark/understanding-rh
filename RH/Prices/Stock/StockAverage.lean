module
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
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
open Patch Filter
namespace ShortFit
namespace Stock
open Finset
open scoped BigOperators
variable {K ι : Type} [Field K] [Fintype ι] {r b : Cube.Batch}
variable [Nonempty ι]

lemma tiles_real (r b : Batch) :
    (#(grid ι (N r b)):ℝ) = N r b * (J ι r b:ℝ) := by
  rw [← Fintype.card_coe]
  exact_mod_cast tiles (ι := ι) r b

lemma core_real (r b : Batch) :
    (#(grid ι (Cube.core r b)):ℝ) =
      N r b * (J ι r b:ℝ) * (1-r.h)^Fintype.card ι := by
  rw [← tiles_real, card_grid, card_grid, Nat.cast_pow, Nat.cast_pow,
    ← mul_pow, ← core_div_N r b, mul_div_cancel₀ _ (by exact_mod_cast (N_pos ..).ne')]

end Stock
end ShortFit
end
