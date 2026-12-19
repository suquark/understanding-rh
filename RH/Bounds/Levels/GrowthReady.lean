import RH.Bounds.Levels.GrowthScale
import RH.Bounds.Levels.LevelLaunch
import RH.Primes.Grid.GrowthDeck
import RH.Primes.Grid.RationalStart

/-! Every printed input at the ordinary starting scale satisfies the
termination condition for recomputing the high windows. The generator
does not take a witness of a successful price comparison. -/
namespace ResidueGrowth.Grid
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes ExactBands Activation.High DigitSum
open ExactPrice ExactPrice.Temperatures
open ExactPrice.Offset

variable {q J t A : ℕ} [Fact q.Prime]

theorem wait_ok (hJ : 100000 ≤ J) (hb : 2 ≤ q^t) (cut : Round.roundCut q J A ≤ q^t)
    (z : Fin (width (q^t) ((q^t)^J)) → Fin (2*t)) :
    Levels.shiftReady q t J z := by
  have hp := (Fact.out : q.Prime)
  have hm : 4 ≤ (q^t)^J := (Nat.pow_le_pow_left hb 2).trans
    (Nat.pow_le_pow_right (by omega) ((by decide : 2 ≤ 100000).trans hJ))
  obtain ⟨L,I,code,_,hi⟩ := rows_ok hp.one_lt hJ rfl rfl cut z
  exact Restart.wait_of_length hm code.1.core_length hp.pos (Levels.second q _).property.one_lt hi

local instance principal : Fact (Nat.Prime 1000003) := ⟨by norm_num⟩

theorem ready (hJ : 100000 ≤ J) (_hA : 0 < A) (i : Cases J A) : Levels.shiftReady 1000003 (Ordinary.start J A) J i.val.2 := by
  have step := scale_ready J A
  exact wait_ok (q:=1000003) hJ step.1 step.2 i.val.2

variable (hJ : 100000 ≤ J) (hA : 0 < A) (i : Cases J A)
    {E F : Type} {n : ℕ} (a : RowBook E F n)

def orders := Levels.launch a 1000003 (Ordinary.start J A) J A i.val.2 i.val.1 (ready hJ hA i)

end ResidueGrowth.Grid
