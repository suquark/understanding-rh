module
public import RH.Certificates.Logarithms.IssueBundle
public import RH.Certificates.Tables.SparsePrime

/-! A cofinal sequence of arithmetic requests. The nth list is obtained
by trying the first n integers. A task needs the cost of its target, the cost
of one wire at a time, and one prime test at a time. They refer to the
same row also when the tests carry different sets of sites. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice
namespace ExactPrice.Issue
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)

open Filter
open scoped Certified.RationalRead.Sparse

abbrev Input := Σ j : RationalRead.Job, Option ((Grid × Grid) ⊕ RationalRead.Query j)

def printOne (i : Input) : Panel :=
  match i with
  | ⟨j,none⟩ => ⟨j,[],[]⟩
  | ⟨j,some (.inl e)⟩ => ⟨j,[],[e]⟩
  | ⟨j,some (.inr q)⟩ => ⟨j,[q],[]⟩

def panelsThrough (n : ℕ) : List Panel :=
  ((List.range n).filterMap (Encodable.decode (α:=Input))).map printOne

theorem printed (i : Input) {n : ℕ} (h : Encodable.encode i < n) :
    printOne i ∈ panelsThrough n :=
  List.mem_map.mpr ⟨i,List.mem_filterMap.mpr ⟨_,List.mem_range.mpr h,Encodable.encodek _⟩,rfl⟩

noncomputable section

def Paid (d : Unified.Bundle K) (x : Unified.Row K) :=
  Asked d.1 d.2.1 d.2.2 0 x.H (x.P d.1)

theorem completed (j : RationalRead.Job) (i : Unified.Item (j.task w)) :
    ∃ t : RationalRead.Query j, (t.item w).v = i.v ∧ (t.item w).t = i.t := by
  obtain ⟨p,hp⟩ := j.place_full w i.v
  obtain ⟨r,ok,eq⟩ := PrimeRule.cover w i.rat i.real
  rw [i.grid] at eq
  rw [← hp] at ok eq
  exact ⟨⟨(p,r),ok⟩,Subtype.ext hp,eq⟩

end
end ExactPrice.Issue
end
