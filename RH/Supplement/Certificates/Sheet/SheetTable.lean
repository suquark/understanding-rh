module
public import RH.Supplement.Certificates.Sheet.SheetRows

/-! The ordinary table input contains integer entries, a finite set
of rational positions with coordinate labels, and the primes as
natural numbers. Rows of the rectangular table may be zero. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Issue.Sheet

structure Table where
  n : ℕ
  m : ℕ
  site : Fin m → Grid
  color : Fin m → Fin n → ℕ
  value : Fin n → ℤ
  primes : List ℕ

namespace Table
variable (a : Table)

def Good := ColorLaw a.color ∧ (∃ i, a.value i ≠ 0) ∧ ∀ p ∈ a.primes, p.Prime
instance : Decidable a.Good := by unfold Good; infer_instance

def support (ok : a.Good) : Finset Nat.Primes :=
  (a.primes.attach.map fun p => (⟨p.val,ok.2.2 p.val p.prop⟩ : Nat.Primes)).toFinset

def cell (ok : a.Good) : RawCode :=
  ⟨a.n,a.m,a.site,a.color,fun i => a.value i,ok.1⟩

theorem mem (ok : a.Good) (p : Nat.Primes) :
    p ∈ a.support ok ↔ p.val ∈ a.primes := by
  erw [support,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨q,_,rfl⟩
    exact q.prop
  exact fun h => ⟨⟨p.val,h⟩,List.mem_attach ..,Subtype.ext rfl⟩

theorem integral (ok : a.Good) : integerTarget (a.cell ok) = true := by
  simpa [cell,integerTarget,live] using ok.2.1

def job (ok : a.Good) : RationalRead.Job := ⟨a.support ok,a.cell ok,a.integral ok⟩

def read : Option RationalRead.Job := if ok : a.Good then some (a.job ok) else none

theorem exact {j : RationalRead.Job} (h : a.read = some j) :
    (∀ p : Nat.Primes, p ∈ j.primes ↔ p.val ∈ a.primes) ∧
    squareMass j.cell = ∑ i, (a.value i).natAbs ^ 2 := by
  unfold read at h
  split at h
  · rename_i ok
    cases h
    exact ⟨a.mem ok,by simp only [job,cell,squareMass,Rat.num_intCast]; rfl⟩
  · contradiction

end Table
end ExactPrice.Issue.Sheet
end
