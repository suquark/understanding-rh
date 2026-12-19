import RH.Primes.Grid.GrowthDeck
import RH.Primes.Grid.RationalStart

namespace ResidueGrowth.Grid
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes

abbrev Cases (J A : ℕ) :=
  ↥(inputs A (Ordinary.base J A) ((Ordinary.base J A)^J) (Ordinary.start J A))

theorem scale_ready (J A : ℕ) :
    2 ≤ Ordinary.base J A ∧ Round.roundCut 1000003 J A ≤ Ordinary.base J A := by
  obtain ⟨cut,_,_,large,_⟩ := Ordinary.ready J A
  exact ⟨le_trans (by decide : 2 ≤ 2*43) large,cut⟩

end ResidueGrowth.Grid
