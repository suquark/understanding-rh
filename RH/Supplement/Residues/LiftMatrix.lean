module
public import RH.Supplement.Residues.LiftDilation
public import RH.Digits.Residues.Rules.IndexRestriction

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open PriceDescent RationalRead
attribute [local instance] nf pb
variable {p : ℕ} [Fact p.Prime] (a b : Lift p)

def contraction (A : Matrix (tableOf a) (tableOf b)) : Option (Request p) :=
  if correct (tableOf a) (tableOf b) A then some (lower a b) else none

theorem contracts (q : Nat.Primes) (x y : Lift q.val) :
    (x.name.val.Res y.name.val ↔ ∃ A, contraction x y A = some (lower x y)) ∧
    ∀ A t, contraction x y A = some t → Work.trueFor q t := by
  constructor
  · change ((tableOf x).name.val.Res (tableOf y).name.val ↔ _)
    rw [← checked]
    simp [contraction]
  intro A t h
  unfold contraction at h
  split at h
  next e =>
    rw [← Option.some.inj h]
    exact decreases _ _ _ ((checked (tableOf x) (tableOf y)).mp ⟨A,e⟩)
  contradiction

end ExactPrice.Residue.Room
end
