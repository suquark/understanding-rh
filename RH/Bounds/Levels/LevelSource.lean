module
public import RH.Bounds.Levels.LevelStart
public import RH.Bounds.PrimePowers.High.Bridge

/-! The complete sheet is computed from the signed digit table, the
endpoint tables and the increasing test for simultaneous prime windows. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation High High.History
open NumberField Primes
namespace ExactPrice.Temperatures
open Offset
open DigitSum

namespace Levels

def source {E I : Type} {n : ℕ} (a : RowBook E I n) (q b m ell J C A d : ℕ)
    (pick : Select) (DL DH : IntervalTable) : FiniteSlopes.Sheet E × List FiniteSlopes.Branch :=
  fromWindows A a.output (start a (Slopes.lowStep b J C) DL)
    q b m ell (High.slots A m ell) d pick DH

end Levels
end ExactPrice.Temperatures
end
