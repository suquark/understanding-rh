import RH.IntegerTest.Assembly.ResolveStage
import RH.Digits.Corrections.Polynomial.Direct

/-! The same integer formula applies at every high digit.
The size hypothesis enters only its proof of correctness. -/
namespace ResidueGrowth.Ordinary
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Clock.Arithmetic

def formula (j A : ℕ) : Expression j A :=
  Clock.tree q (length j A) (clockWidth q (length j A))

theorem formula_ok {j : ℕ} (hj : 100000 ≤ j) (A : ℕ) : CorrectFor j A (formula j A) :=
  common (p := stage hj A) (Clock.tree_ok (stage hj A))

def table (j A : ℕ) : DigitSum.Packed (copies j A) := single j A (formula j A)

end ResidueGrowth.Ordinary
