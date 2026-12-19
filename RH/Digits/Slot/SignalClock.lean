import RH.Digits.Slot.SignalRange
import RH.Digits.Corrections.Evaluate.ClockJob
import RH.Digits.Corrections.Expansion.DemandPairJobs
import RH.Digits.Corrections.Expansion.TurnIssue
import RH.Digits.Corrections.Expansion.UpgradeOn

/-! The pulse scale varies with the position j. The clock size is
common to the entire row, including every job in every high position. -/
namespace ResidueGrowth.Ordinary
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Primes Resonance Clock.Upgrade

def clockWidth (q m : ℕ) := jobWidth q 1 43 200002 10000 m

end ResidueGrowth.Ordinary
