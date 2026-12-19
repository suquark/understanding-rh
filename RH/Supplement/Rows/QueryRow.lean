import RH.Supplement.Rows.CellData
import RH.Supplement.Rows.RowProposal

/-! A total numerical query. Only (j,A) set the scale. The other
arguments choose a finite row, an offset and a minimum prefix. -/
namespace ResidueGrowth.Ordinary.Listing
open OAI.NumberTheory.ExtendedRiemannHypothesis
open ExactPrice RationalOnly Issue Residue Temperatures

structure Reply where
  heat : ℕ
  bound : ℕ
  prefixLen : ℕ
  prices : List Amount
  decision : Peak.Verdict
  paid : Bool

def response {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A)
    (idx : Grid.Cases j A) (offset floor : ℕ) : Option Reply := do
  let r := run hj ha idx
  let k := r.k + offset
  let a := Request.pair hj ha idx offset floor
  let (l,v,ok) ← Peak.inspect r.plan r.jobs k a.1 a.2
  return ⟨k,a.1,a.2,l,v,ok⟩

def query (j A i offset floor : ℕ) : Option Reply :=
  if h : 100000 ≤ j ∧ 0 < A then
    (row j A i).bind (fun r => response h.1 h.2 r offset floor)
  else none

theorem rejected {j A : ℕ} (h : ¬ (100000 ≤ j ∧ 0 < A)) (i offset floor : ℕ) :
    query j A i offset floor = none := by rw [query,dite_eq_right h]

theorem exhausted {j A i : ℕ} (hi : number j A ≤ i) (offset floor : ℕ) :
    query j A i offset floor = none := by
  rw [query]
  split
  · rw [stops hi]; rfl
  · rfl

set_option maxHeartbeats 650000 in
theorem delivered {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A)
    (idx : Grid.Cases j A) {i : ℕ} (at_i : row j A i = some idx) (offset floor : ℕ) :
    let r := run hj ha idx
    let k := r.k + offset
    let a := Request.pair hj ha idx offset floor
    floor ≤ a.1 ∧ floor ≤ a.2 ∧
      ∃ l f, query j A i offset floor = some ⟨k,a.1,a.2,l,.high f,true⟩ ∧
        Certificate.check (prefixAt a.2) l = true ∧
        Peak.paid (Grid.orders hj ha idx (table j A).book) k a.1 a.2 l = true := by
  intro r k a
  have early := Request.minimal hj ha idx offset floor
  obtain ⟨l,f,win⟩ := Request.later hj ha idx offset floor a.2 le_rfl
  change Peak.inspect r.plan r.jobs k a.1 a.2 = some (l,.high f,true) at win
  have pair := (Peak.inspect_iff ..).mp win
  refine ⟨early.1,early.2.1,l,f,?_,(Peak.actual _ _ _ _ pair.1).1,?_⟩
  · simp only [query,dite_eq_left (And.intro hj ha),at_i,Option.bind_some,
      response,Option.bind_eq_bind]
    dsimp only [k,r,a] at win
    rw [win]
    rfl
  · rw [← run_jobs hj ha idx]
    exact pair.2

theorem total {j A i : ℕ} (hj : 100000 ≤ j) (ha : 0 < A) (hi : i < number j A)
    (offset floor : ℕ) : (query j A i offset floor).isSome = true := by
  have h : i < (list (domain j A)).length := by rw [size]; exact hi
  obtain ⟨_,_,l,f,win,_⟩ := delivered hj ha _ (List.getElem?_eq_getElem h) offset floor
  rw [win]; rfl

end ResidueGrowth.Ordinary.Listing
