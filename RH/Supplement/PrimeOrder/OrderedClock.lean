import RH.Supplement.PrimeOrder.OrderedCut
import RH.Bounds.Choices.Convene
import RH.Bounds.Stage.StageResult
import RH.Digits.Residues.Survey.ResidueJoint
import RH.Prices.Places.Joint.WireSheet
import RH.Digits.Residues.Survey.ResidueWinner
import RH.Primes.Intervals.RationalWindow
import RH.Bounds.PrimePowers.High.Bridge

/-! Read the arithmetic table of interval endpoints. Wait occurs only
in an erased termination proof for the finite-window search. -/
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitSum High Primes
open ExactPrice.Temperatures
namespace ExactPrice.Offset.PageOrder
open Restart

def source (q b m ell A : ℕ) (core upper : Table) (live : Wait q m ell core) :=
  History.clusters q b m ell (slots A m ell) A 1
    (shiftAt q m ell core (1/(16000*A)) live) upper

theorem source_eq {q : ℕ} {P : ScaleParams} (s : Scale q P)
    (A : ℕ) (hq : 0 < q) (hu : ((1/(16000*A):ℚ):ℝ) = (radius P).inner / 2)
    (core upper : Table) (ic : Prints core s.core) (ell : ℕ) (he : 1 < ell) :
    let pick := Restart.shiftAt q s.m ell core (1/(16000*A)) (Restart.live s hq he ic)
    source q s.b s.m ell A core upper (Restart.live s hq he ic) =
      History.clusters q s.b s.m ell (slots A s.m ell) A (Module.finrank ℚ ℚ) pick upper ∧
    GridJoint s (Module.finrank ℚ ℚ) (slots A s.m ell) (Real.log ell) pick := by
  refine ⟨?_,Restart.single_joint s hq he ic hu⟩
  rw [Module.finrank_self]
  rfl

end ExactPrice.Offset.PageOrder
