import RH.Digits.Rows.RowReady
import RH.Bounds.Choices.CounterMatch
import RH.Bounds.Levels.RoofApplied
import RH.Bounds.Stage.StageHigh
import RH.Digits.Comparison.ComparisonOn
import RH.Primes.Intervals.RationalWindow
import RH.Bounds.Levels.LevelSource

/-! Numeric entry for the ordinary rational-prime windows. A row book
contains the alphabet, its low rules and every integer coefficient. -/
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitSum Primes High
open NumberField
namespace ExactPrice.Temperatures.Levels

variable {E I : Type} {n : ℕ} (a : RowBook E I n)
    (q b m p J C A : ℕ) [Fact p.Prime] [Fact q.Prime]
    (DL DI DH : IntervalTable) (ok : Restart.Wait q m p DI)

def rowsAt : FiniteSlopes.Sheet E × List FiniteSlopes.Branch :=
  source a q b m p J C A 1 (Restart.shiftAt q m p DI (1/(16000*A)) ok) DL DH

def ordersAt : ℕ → CommonRow.Demand :=
  let u := rowsAt a q b m p J C A DL DI DH ok
  u.1.orders p q m
    (a.points ∘ a.order.enum) (a.speed ∘ a.order.enum) a.data a.output u.2 n

end ExactPrice.Temperatures.Levels
