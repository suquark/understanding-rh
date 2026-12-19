module
public import RH.Bounds.Stage.StageReach
import Mathlib.Tactic.Linarith

/-! Soundness of the finite check. No sector geometry is needed
here. Given the two endpoint estimates, the certified error is at most
ten times the mesh size, independently of the temperature. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures
open RationalOnly Issue Residue

open PriceDescent

theorem gap : 10 * slack.val ≤ 1 := by
  have h := (Grid.rounding_spec 32).2
  change slack.val ≤ _ at h
  norm_num at h
  linarith only [h]

namespace Plan
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) (Z : Kit K)
variable (P : Plan)

/-- Compare rational powers before taking logarithms. -/
def within (x : Reading → Amount) (f : Line) : Bool :=
  !(Amount.le ((up f).calcAt x) (P.left.calcAt x)) &&
    !(Amount.le ((up P.right).calcAt x) (f.calcAt x))

theorem within_iff (x : Reading → Amount) (f : Line) :
    P.within x f = true ↔ P.left.eval (read x) < f.eval (read x) + 4 * slack.val ∧
      f.eval (read x) < P.right.eval (read x) + 4 * slack.val := by
  have aux (a b : Amount) : (!a.le b) = true ↔ b.val < a.val := by
    rw [← not_le,← Amount.le_iff]
    cases a.le b <;> decide
  simp only [within,Bool.and_eq_true,aux,Lin.correct,up_ok]
  rfl

end Plan
end ExactPrice.Temperatures
end
