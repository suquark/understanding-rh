import RH.Supplement.Mertens.GrowthReceipt
import RH.Supplement.Rows.CaseList

/-! A row can be checked by multiplying rational powers. The common
precision is chosen by a terminating search before asking for its row. -/
namespace ResidueGrowth.Ordinary.Listing
open ExactPrice

def precision (j A : ℕ) : Option ℕ :=
  if h : 100000 ≤ j ∧ 0 < A then some (witness j A h.1 h.2) else none

def estimate (j A i : ℕ) : Option (ℚ × Amount) := do
  if 100000 ≤ j ∧ 0 < A then
    let r ← row j A i
    return (Grid.result A q r.val, Grid.amount A q r.val)
  else none

def threshold (j A d : ℕ) : Amount :=
  Grid.floorPrice q (base j A) (length j A) d

theorem precision_ok {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A) :
    ∃ d, precision j A = some d ∧ accepts j A d = true ∧
      ∀ d' < d, accepts j A d' = false := by
  exact ⟨witness j A hj ha,by rw [precision,dite_eq_left (And.intro hj ha)],witness_spec j A hj ha⟩

theorem accepted_row {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A)
    (idx : Grid.Cases j A) {i : ℕ} (at_i : row j A i = some idx)
    {n : ℕ} (ok : accepts j A n = true) :
    let x := Grid.result A q idx.val
    let a := Grid.amount A q idx.val
    estimate j A i = some (x,a) ∧
      x ∈ Grid.stationsFor A q (base j A) (length j A) idx.val.1 ∧
      (threshold j A n).le a = false ∧
      a.val < limitAt q (base j A) (length j A) := by
  unfold accepts at ok
  have good := Grid.verify_sound ok
  rw [Grid.verify,decide_eq_true_eq] at ok
  have e := ok idx.val idx.property
  refine ⟨?_,e.1,e.2,(good _ idx.property).2⟩
  simp only [estimate,ite_eq_left (And.intro hj ha),at_i,Option.bind_eq_bind,Option.bind_some]
  rfl
theorem estimate_ok {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A)
    (idx : Grid.Cases j A) {i : ℕ} (at_i : row j A i = some idx)
    {d : ℕ} (hd : precision j A = some d) :
    let x := Grid.result A q idx.val
    let a := Grid.amount A q idx.val
    estimate j A i = some (x,a) ∧
      x ∈ Grid.stationsFor A q (base j A) (length j A) idx.val.1 ∧
      (threshold j A d).le a = false ∧
      a.val < limitAt q (base j A) (length j A) := by
  obtain ⟨d',eq,hit,_⟩ := precision_ok hj ha
  cases Option.some.inj (eq.symm.trans hd)
  exact accepted_row hj ha idx at_i hit

theorem total_estimate {j A i : ℕ} (hj : 100000 ≤ j) (ha : 0 < A) (hi : i < number j A) :
    (estimate j A i).isSome = true := by
  have h : i < (list (domain j A)).length := by rw [size]; exact hi
  obtain ⟨d,hd,_⟩ := precision_ok hj ha
  have result := estimate_ok hj ha _ (List.getElem?_eq_getElem h) hd
  rw [result.1]; rfl

end ResidueGrowth.Ordinary.Listing
