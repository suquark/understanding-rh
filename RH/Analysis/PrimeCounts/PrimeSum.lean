import RH.Analysis.PrimeCounts.PoissonWindow
import RH.Analysis.Windows.Dirichlet

/-! Use the arithmetic prime mass at every stage, including the full sum. -/
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Disk

def primeSum (α c u : ℝ) (k : ℕ) : ℝ :=
  ∑' p : Nat.Primes, dLog p * win (α*(Real.log p.val+u)) (α*c) k

end Disk
