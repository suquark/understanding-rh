import RH.Analysis.PrimeCounts.PrimeSum
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace Disk
open scoped ComplexConjugate

/-- A lower bound for the contribution of a single nearest conjugate pair.
The amplitude and error constants and all phases are fixed before u is chosen. -/
def PrimeWaveBound : Prop :=
  ∀ (α c : ℝ) (a : ℂ) (R : ℝ),
    4 ≤ α → 0 < c → 1 < ‖a‖ → ‖a‖ < R → R < 1 + 1 / (2 * α) →
    0 < a.im → 1 < a.re →
    riemannZeta (1 - (α : ℂ) * (a - 1)) = 0 →
    (∀ z : ℂ, ‖z‖ ≤ R → riemannZeta (1 - (α : ℂ) * (z - 1)) = 0 →
      z = a ∨ z = conj a) →
    ∃ (L M C : ℝ) (θ : ℕ → ℝ), 0 < L ∧ 0 ≤ M ∧
      ∀ u : ℝ, 0 ≤ u → ∀ k : ℕ,
        L * Real.exp (α * (a.re - 1) * u) / ‖a‖^k * Real.cos (α * a.im * u + θ k) ≤
          primeSum α c u k - c + M * Real.exp (C*u) / R^k

end Disk
