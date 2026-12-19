import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace Disk
open scoped ComplexConjugate

/-- A lower bound tested only at a strictly nearest conjugate pair. -/
def NearestBound : Prop :=
  ∀ (J : ℕ), 100000 ≤ J → ∀ (α : ℝ), 4 ≤ α →
    256 ≤ α * (1 / (4 * (J:ℝ) + 200)) ^ 2 →
    ∀ (a : ℂ) (R : ℝ), 1 < ‖a‖ → ‖a‖ < R → R < 1 + 1 / (2 * α) →
    0 < a.im → 1 < a.re → riemannZeta (1 - (α : ℂ) * (a - 1)) = 0 →
    (∀ z : ℂ, ‖z‖ ≤ R → riemannZeta (1 - (α : ℂ) * (z - 1)) = 0 →
      z = a ∨ z = conj a) →
    ((J:ℝ) - 1) / (2 * (J:ℝ) + 100) ≤ α * Real.log ‖a‖

end Disk
