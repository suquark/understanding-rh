import RH.IntegerTest.Assembly.ResolveSearch

/-! One length and one arithmetic expression determine the row book
before we enumerate the admissible shifts. -/
namespace ResidueGrowth
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes

namespace Ordinary

/-- For each k from the printed starting value on, a finite search finds
a lower certificate. Excess at every dilation would preclude every
such certificate for all sufficiently large k. -/
theorem checked_from_tables {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A) :
    Grid.Good A q (base j A) (length j A) (start j A) := by
  intro row mem
  let idx : Grid.Cases j A := ⟨row,mem⟩
  obtain ⟨live,ruled⟩ := readings_for hj ha idx
  change Within idx
  by_contra h
  exact single_use (run hj ha idx)
    live (ruled h)

end Ordinary
end ResidueGrowth
