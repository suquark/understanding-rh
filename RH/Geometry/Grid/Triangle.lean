module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Grid.Blend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
public import RH.Prices.Local.ApproxChart
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Log
open OAI.NumberTheory.Transcendence Tensor WireGeometry Set
namespace GridApprox
@[expose] public noncomputable section

def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

lemma pair_sq (X Y : Plane) :
    dist X Y^2 = (X 0 - Y 0)^2 + (X 1 - Y 1)^2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,PiLp.sub_apply,PiLp.sub_apply]

end
end GridApprox
