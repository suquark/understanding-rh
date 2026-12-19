import RH.IntegerTest.Assembly.DirectClock
import RH.IntegerTest.Assembly.ResolveGrid
namespace ResidueGrowth.Ordinary
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Clock.Arithmetic
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.RationalRead.LocalBound.FiniteDemand Filter NumberField
open Primes Activation Envelope Unified Setting FiniteRows Unified.Observation Thermal.Witness
open DigitSum Resonance ExactPrice.Temperatures TensorRate

local instance nfPairSearch : NumberField rationals := NumberField.of_ringEquiv ℚ rationals identify
local instance primePairSearch : PrimeBase rationals := PrimeBase.of_equiv identify

variable {j : ℕ} (hj : 100000 ≤ j) (A : ℕ)

def run {A : ℕ} (ha : 0 < A) (idx : Grid.Cases j A) : ExactPrice.Temperatures.Levels.FixedRun :=
  Grid.fixed hj ha idx (table j A).book

theorem run_jobs {A : ℕ} (ha : 0 < A) (idx : Grid.Cases j A) :
    (run hj ha idx).jobs = Grid.orders hj ha idx (table j A).book :=
  Grid.fixed_jobs hj ha idx (table j A).book

theorem stable_for {A : ℕ} (ha : 0 < A) (idx : Grid.Cases j A) :
    (run hj ha idx).Stable :=
  (at_row hj ha idx).1

/-- The run is issued before a violation of the prime bound is considered. -/
theorem readings_for {A : ℕ} (ha : 0 < A) (idx : Grid.Cases j A) :
    let r := run hj ha idx
    r.Stable ∧ (¬ Within idx → ExactPrice.Temperatures.Peak.Excludes r.plan) := by
  obtain ⟨live,ruled⟩ := at_row hj ha idx
  let _ := rationalChart
  exact ⟨live,fun miss => ruled miss (High.row_estimate _ _)⟩

end ResidueGrowth.Ordinary
