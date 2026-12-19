import RH.Digits.Slot.SignalClock
import RH.Bounds.Levels.GrowthScale
import RH.Digits.Rows.RowBegin

/-! Fix J, A, and a legal pair of endpoint tables. The same digit
positions and pulse scales serve every pair of endpoint tables at
these two indices, and the same clock width serves every position. -/
namespace ResidueGrowth.Ordinary
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Resonance NumberField DigitSum
open Clock.Upgrade

def length (J A : ℕ) := (base J A)^J
def depth (J A : ℕ) := length J A * (base J A)^2
def count (J A : ℕ) := depth J A - length J A

def atIndex (J A : ℕ) (i : Fin (count J A)) := pulse q (length J A) (depth J A) i

local instance mainQ : Fact q.Prime := ⟨by unfold q; norm_num⟩

/-- Supply one arithmetic circuit for a single position. The fold
below enumerates positions and produces the row for the high test. -/
def pack (J A n : ℕ) (act : Slot q → Addend n) : Packed n :=
  Packed.run q (length J A) pad n (depth J A) (fun i => act (atIndex J A i))

end ResidueGrowth.Ordinary
