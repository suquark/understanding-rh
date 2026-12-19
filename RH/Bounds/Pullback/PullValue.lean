module
public import RH.Bounds.Pullback.PullBook

/-! The finite comparison works both for a specified H17 sheet and
for the trial filter used in the proof. The same list of instructions
serves both interpretations. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

open RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
open Filter Real
noncomputable section
variable {X Y : Type} [Finite X] [Finite Y]
    {d e : Data X} {V W : View Plane X}
    {K : Subfield ℂ} (w : ℚ ≃+* K)

theorem pull_value (h : Shows d.cols V) (ys : Labels Y) (f : Y → X)
    (u : Obj K Plane → ℝ)
    (yes : Reads (move d ys f) (natPage u ∘ RationalRead.seen w)) :
    Direct.valueAt u (V.comap f) ≤ Direct.valueAt u V := by
  have e := pass_move d ys f _ yes
  have k : Shows (pull d ys f).cols (V.comap f) := h.pull f
  simp only [Function.comp_apply,identity _ w k,identity _ w h] at e
  exact e

end

end ExactPrice.Pullback
end
