import RH.Digits.Assembly.WholeBase
import RH.Geometry.Width.Cell
import Mathlib.Tactic.Linarith

/-! Intersect the requested support with that of the second share.
On the upper half-plane the new condition is redundant. -/
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped RealInnerProductSpace
namespace UniformDigits.Whole

def clipped (N : ℕ) (f : PL) : PL := f ⊓ (Cell.seg (xPlus N)).support

theorem clipped_apply (N : ℕ) (f : PL) (P : Plane) :
    clipped N f P = min (f P) (max (P 0 + (N:ℝ)*P 1) 0) := by
  rw [clipped,PL.inf_apply,Cell.support_seg]
  simp [xPlus,plane_inner]

theorem clipped_le (N : ℕ) (f : PL) (P : Plane) : clipped N f P ≤ f P := by
  rw [clipped_apply]
  exact min_le_left ..

theorem clipped_upper (N : ℕ) {f : PL} (hw : ∀ P : Plane, f P ≤ max (P 0) 0)
    {P : Plane} (hp : 0 ≤ P 1) : clipped N f P = f P := by
  rw [clipped_apply]
  exact min_eq_left ((hw P).trans
    (max_le_max (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp)) le_rfl))

end UniformDigits.Whole
end
