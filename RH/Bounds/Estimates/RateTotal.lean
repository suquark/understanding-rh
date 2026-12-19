module
public import RH.Bounds.Estimates.RatePrice
public import RH.Digits.Residues.Costs.ResidueShift
import Mathlib.Tactic.Ring

/-! Subtract every original or capped charge once, in the supplied
index order. A repeated index is removed before summation. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels
open Certified Certified.Watch Certified.RationalRead.LocalBound.FiniteDemand
open ExactPrice.Offset NumberField
namespace ExactPrice.Temperatures

def Height.loss (v : Height) (k : ℕ) := multiply (-1/(k:ℚ)) v.intercept

theorem Height.Matches.loss_ok {s : Tent} {v : Height} (h : v.Matches s) (k : ℕ) :
    Reads (v.loss k) (-(s.row.b / k)) := by
  rw [loss,show -(s.row.b / k) = ((-1/(k:ℚ):ℚ):ℝ)*s.row.b by push_cast; ring]
  exact h.intercept_ok.mul _

theorem Height.Matches.income_ok {s : Tent} {v : Height} (h : v.Matches s) (k : ℕ)
    (i : s.I) : Reads (v.loss k) ((s.head i).b / k) := by
  rw [h.neg,neg_div]
  exact h.loss_ok k

theorem reads_zero : Reads (fun _ => Amount.zero) 0 :=
  fun k => by simpa using (PriceDescent.Grid.rounding_spec k).1.le

end ExactPrice.Temperatures
end
