import RH.Bounds.Levels.GrowthReady
import RH.Bounds.Levels.RoofLevel

/-! The ordinary row book and the chosen interval table determine
one temperature. No test on a returned price enters this selection. -/
namespace ResidueGrowth.Grid
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes ExactBands Activation.High DigitSum
open ExactPrice ExactPrice.Temperatures
open ExactPrice.Offset

variable {J A : ℕ} (hJ : 100000 ≤ J) (hA : 0 < A) (i : Cases J A)
    {E F : Type} {n : ℕ} (a : RowBook E F n)

attribute [local instance] principal

def fixed : Levels.FixedRun :=
  Levels.runAt a 1000003 J A i.val.1 (Ordinary.start J A) i.val.2 (ready hJ hA i)

theorem fixed_jobs : (fixed hJ hA i a).jobs = orders hJ hA i a :=
  Levels.runAt_jobs a 1000003 J A i.val.1 (Ordinary.start J A) i.val.2 (ready hJ hA i)

end ResidueGrowth.Grid
