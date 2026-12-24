import RH.RampMainSingle
import Supplement.Recovery.RecoveryMain

/-! This supplement uses the main theorem. Its statements and
computations are not hypotheses of that theorem. -/
noncomputable section
open scoped ComplexConjugate Topology
open Filter Disk.PrimePoles Disk.PrimeRadius Metric OAI.NumberTheory.ExtendedRiemannHypothesis.Primes Ordinary
namespace Disk.Recovery

/-- Reconstruction from four coefficients. The given series is the continuation of the
corrected coefficients on the unit disk. The roots and the two zeta
zeros in Result are paired with the lower and upper half-planes. -/
theorem reconstruction {q α : ℝ} (hq : 1 < q) (ha : 0 < α) :
    (∀ u : ℝ, 0 ≤ u → ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun k => (coeff α (Real.log q) u k:ℂ)*z^k) (seriesValue α (Real.log q) u z)) ∧
    ((∃ z : ℂ, ‖z‖ < outer α ∧ ¬AnalyticAt ℂ (seriesValue α (Real.log q) 0) z) →
      ∃ a : ℂ, ‖a‖ < outer α ∧ 0 < a.im ∧
        (¬AnalyticAt ℂ (seriesValue α (Real.log q) 0) a) ∧
        (∀ z : ℂ, ‖z‖ < outer α → ¬AnalyticAt ℂ (seriesValue α (Real.log q) 0) z → ‖a‖ ≤ ‖z‖) ∧
        Result α (Real.log q) a) :=
  ⟨fun _ hu _ hz => series ha (Real.log_pos hq) hu hz,
    four_coefficients RampSingleBand.from_binary_tables ha (Real.log_pos hq)⟩

end Disk.Recovery
end
