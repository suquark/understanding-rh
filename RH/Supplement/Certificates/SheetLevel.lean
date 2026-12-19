module
public import RH.Supplement.Certificates.SheetCode
public import RH.Supplement.Certificates.SheetLedger

/-! The input is now only a list of integer tables and a level.
No local inequalities, auxiliary arrays, or witnesses are supplied. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound
namespace ExactPrice.Payments.Sparse.Level

open Issue.Sheet Sheet.Round

variable (k : ℕ) (a : Sheet.Table)

def enter : Sheet.Data :=
  ⟨a,match a.read with
    | none => []
    | some j => Sheet.Round.requests j k,
    edges k⟩

theorem printed : (enter k a).compile.isSome = true ↔ a.Good := by
  rw [accepted]
  refine ⟨fun ⟨ok,_⟩ => ok,?_⟩
  intro h
  refine ⟨h,?_⟩
  intro d mem
  change admitted (a.job h) d
  simp only [enter,Sheet.Table.read,dite_eq_left h] at mem
  exact ((included (a.job h) k d).mp mem).2

variable (geo : List Request) (tables : List Sheet.Table)

def compute := Sparse.run geo (tables.map (enter k))

theorem returns : (compute k geo tables).isSome = true ↔ ∀ a ∈ tables, a.Good := by
  rw [compute,Sparse.returns]
  simp only [← accepted,List.forall_mem_map,printed]

structure Complete (a : Sheet.Table) (j : RationalRead.Job) (r : Reading → ℝ)
    : Prop extends Report (enter k a) j r where
  scan : ∀ d : Sheet.Action, slot d.2 < k → admitted j d →
    ∃ p : ↥j.primes, p.val.val = d.1 ∧ Law d.1 (H r) (P j r p) d.2
  wire_price : ∀ e : Grid × Grid, Encodable.encode e < k →
    ∀ p, P j r p (wire e) = H r (wire e)

variable {n : GroundInput} {l : List Amount}

theorem checked (ok : compute k geo tables = some (n,l)) :
    Certificate.check n l = true ∧
    ∀ t ∈ tables, ∃ j, Complete k t j (read (Payments.answer n l)) := by
  obtain ⟨cert,h⟩ := verified _ _ ok
  refine ⟨cert,?_⟩
  intro t ht
  obtain ⟨j,hj⟩ := h _ (List.mem_map_of_mem ht)
  refine ⟨j,hj,?_,fun e he => hj.lines e (shown e he)⟩
  intro d bound fit
  apply hj.terms d
  have src : t.read = some j := hj.source
  simp only [enter,src]
  exact (included j k d).mpr ⟨recorded _ bound,fit⟩

end ExactPrice.Payments.Sparse.Level
end
