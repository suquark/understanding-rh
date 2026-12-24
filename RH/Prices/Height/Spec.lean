module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public import RH.Prices.Rules.Defs
public import RH.Tensor.Scalars.Defs

@[expose] public section
namespace HeightCount

theorem log_upper : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

end HeightCount
end
