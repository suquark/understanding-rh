module
public import RH.Supplement.Certificates.SheetReceipt
public import RH.Bounds.PrimePowers.Sector.SectorActual

/-! Direct implementation for the rational base. Numerical answers use
only positive rational bases and positive integer degrees. The proof
of feasibility still depends on the original stock theorem. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound
namespace ExactPrice.Payments.Sparse

open Issue.Sheet
open Certified.RationalRead.LocalBound.FiniteDemand

local instance nf : NumberField rationals := NumberField.of_ringEquiv ℚ rationals identify
local instance prime : PrimeBase rationals := PrimeBase.of_equiv identify

theorem total_map {A B : Type} (f : A → Option B) (xs : List A) :
    (xs.mapM f).isSome = true ↔ ∀ x ∈ xs, (f x).isSome = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons,← ih]
    cases e : f x <;> cases h : xs.mapM f <;> simp [e,h,List.mapM_cons]

theorem accepted (a : Sheet.Data) : a.compile.isSome = true ↔
    ∃ ok : a.target.Good, ∀ d ∈ a.tests, admitted (a.target.job ok) d := by
  by_cases h : a.target.Good
  · have e : a.compile.isSome = (a.tests.mapM (Sheet.submit (a.target.job h))).isSome := by
      unfold Sheet.Data.compile
      rw [Sheet.Table.read,dite_eq_left h]
      cases ev : a.tests.mapM (Sheet.submit (a.target.job h)) <;> simp [ev]
    rw [e,total_map]
    exact ⟨fun v => ⟨h,fun d hd => (Sheet.accept _ d).mp (v d hd)⟩,
      fun ⟨_,v⟩ d hd => (Sheet.accept _ d).mpr (v d hd)⟩
  simp [Data.compile,Table.read,h]

variable (geo : List Request) (data : List Sheet.Data)

def run : Option (GroundInput × List Amount) := do
  let bs ← Sheet.compile data
  let g : GroundInput := ⟨geo,bs⟩
  let l ← solve g
  return (augment g,l)

theorem returns : (run geo data).isSome = true ↔
    ∀ a ∈ data, ∃ ok : a.target.Good, ∀ d ∈ a.tests, admitted (a.target.job ok) d := by
  simp only [← accepted,← total_map]
  change _ ↔ (Sheet.compile data).isSome = true
  unfold run
  cases e : Sheet.compile data with
  | none => rfl
  | some bs =>
    obtain ⟨l,h,_⟩ := Payments.total identify stock.1 stock.2 ⟨geo,bs⟩
    simp [h]

theorem verified {n : GroundInput} {l : List Amount} (ok : run geo data = some (n,l)) :
    Certificate.check n l = true ∧
    ∀ a ∈ data, ∃ j, Report a j (read (Payments.answer n l)) := by
  obtain ⟨bs,c,z⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨x,h,e⟩ := Option.bind_eq_some_iff.mp z
  cases e
  exact ⟨(solved identify h).1,all c (solved identify h).2⟩

theorem on_prefix {bs : List Issue.Panel} (c : Sheet.compile data = some bs)
    (g : GroundInput) {k : ℕ} (hk : Print.cut bs ≤ k)
    {l : List Amount} (ok : Certificate.check (g.grow k) l = true) :
    ∀ a ∈ data, ∃ j, Report a j (read (Payments.answer (g.grow k) l)) :=
  all c (Print.late bs identify g hk ok).1

end ExactPrice.Payments.Sparse
end
