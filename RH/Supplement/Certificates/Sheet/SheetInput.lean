module
public import RH.Supplement.Certificates.Sheet.SheetTable
public import RH.Supplement.Certificates.Sheet.SheetData

/-! First check the prime, the matrix, its image and its price rule.
A malformed operation rejects its whole input. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Issue.Sheet

abbrev Action := ℕ × Computation

variable (j : RationalRead.Job)

def submit (d : Action) : Option (RationalRead.Query j) :=
  if isprime : d.1.Prime then
    let p : Nat.Primes := ⟨d.1,isprime⟩
    if mem : p ∈ j.primes then
      if valid : (Computation.checked d.1 d.2).isSome = true then
        let r := (Computation.checked d.1 d.2).get valid
        some ⟨(⟨p,mem⟩,r),(Option.filter_eq_some_iff.mp
          (show Computation.checked d.1 d.2 = some r from (Option.some_get valid).symm)).2⟩
      else none
    else none
  else none

def admitted (d : Action) : Prop :=
  ∃ p : ↥j.primes, p.val.val = d.1 ∧ (Computation.checked d.1 d.2).isSome = true

theorem accept (d : Action) : (submit j d).isSome = true ↔ admitted j d := by
  constructor
  · unfold submit
    split
    · dsimp only
      split
      · split
        · exact fun _ => ⟨⟨_,‹_›⟩,rfl,‹_›⟩
        · simp
      · simp
    · simp
  rintro ⟨p,e,pass⟩
  have hp : d.1.Prime := e ▸ p.val.property
  have eq : (⟨d.1,hp⟩ : Nat.Primes) = p.val := Subtype.ext e.symm
  rw [submit,dite_eq_left hp]
  dsimp only
  have mem : (⟨d.1,hp⟩ : Nat.Primes) ∈ j.primes := eq.symm ▸ p.property
  erw [dite_eq_left mem,dite_eq_left pass]
  rfl

structure Data where
  target : Table
  tests : List Action
  wires : List (Grid × Grid)

namespace Data
variable (a : Data)

def compile : Option Issue.Panel := do
  let job ← a.target.read
  let requests ← a.tests.mapM (submit job)
  return ⟨job,requests,a.wires⟩

end Data

def compile (data : List Data) := data.mapM Data.compile

end ExactPrice.Issue.Sheet
end
