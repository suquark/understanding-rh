import RH.Bounds.Levels.GrowthFixed
import RH.Bounds.Levels.RoofPrepared
import RH.Bounds.Choices.CounterMatch
import RH.Digits.Slot.SignalEntry
import RH.Digits.Arithmetic.RatBlock

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Envelope Unified Setting FiniteRows Unified.Observation Thermal.Witness
open DigitSum Resonance ExactPrice.Temperatures
open ResidueGrowth
namespace ResidueGrowth.Ordinary

theorem canonical {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A) (idx : Grid.Cases j A)
    {E I : Type} {n : ℕ} (rows : RowBook E I n)
    {q' b m : ℕ} [Fact q'.Prime] (hq : q' = q)
    (hb : b = base j A) (hm : m = b^j)
    (p : Nat.Primes) (hp : p = Levels.second q' m)
    (good : Restart.Wait q' m p.val (ExactBands.rows q' m idx.val.2).2) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    let jobs := ExactBands.rows q' m idx.val.2
    Levels.fixedAt rows q' b m p.val j (100*digitExponent+3) A jobs.1 jobs.2 idx.val.1 good =
      Grid.fixed hj ha idx rows := by
  subst q' b m p
  rfl

theorem single_use (r : Levels.FixedRun) (live : r.Stable) (excluded : Peak.Excludes r.plan) : False :=
  Peak.contradict r.plan r.jobs r.k (fun k h => (live k h).2) excluded

end ResidueGrowth.Ordinary
end
