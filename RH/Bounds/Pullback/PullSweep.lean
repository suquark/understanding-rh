module
public import RH.Bounds.Pullback.PullTarget
public import RH.Digits.Residues.Survey.ResidueSweep
public import RH.Digits.Residues.Costs.ResidueSum

/-! The base formula and every candidate use the same rounding scale.
The margin r satisfies 7 r ≤ 1/(d+1), leaving room for the strict 5 r test. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

open Residue PriceDescent
variable {p : ℕ}

def precision (d : ℕ) := SectorSchema.Shift.precision d 6

def protocol (base : Formula) (table : ℕ → ℕ → List (Sample p)) (d : ℕ) : Sweep p :=
  let k := precision d
  ⟨base k,Grid.rounding k,table k⟩

end ExactPrice.Pullback
end
