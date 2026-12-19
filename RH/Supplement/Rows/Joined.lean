import RH.Supplement.Rows.QueryRow
import RH.Supplement.Rows.Accuracy

/-! One validated request gives the two data sets for the same input.
The lower calculation is available without the upper estimate. The
precision of the upper estimate is certified after the comparison. -/
namespace ResidueGrowth.Ordinary.Listing
open OAI.NumberTheory.ExtendedRiemannHypothesis
open ExactPrice RationalOnly Issue Residue Temperatures

structure Receipt where
  reply : Reply
  station : ℚ
  value : Amount
  index : ℕ

def readBoth (j A i offset floor d : ℕ) : Option Receipt := do
  let reply ← query j A i offset floor
  let (x,price) ← estimate j A i
  let n ← accuracy j A d
  return ⟨reply,x,price,n⟩

theorem invalid {j A : ℕ} (h : ¬ (100000 ≤ j ∧ 0 < A)) (i offset floor d : ℕ) :
    readBoth j A i offset floor d = none := by
  rw [readBoth, rejected h]; rfl

theorem beyond {j A i : ℕ} (hi : number j A ≤ i) (offset floor d : ℕ) :
    readBoth j A i offset floor d = none := by
  rw [readBoth, exhausted hi]; rfl

set_option maxHeartbeats 760000 in
theorem same_row {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A)
    (offset floor d : ℕ) :
    ∃ n, accuracy j A d = some n ∧ d ≤ n ∧
      (∀ m, d ≤ m → m < n → accepts j A m = false) ∧
      0 ≤ limitAt q (base j A) (length j A) - (threshold j A n).val ∧
      limitAt q (base j A) (length j A) - (threshold j A n).val ≤ 1 / ((d:ℝ)+1) ∧
      ∀ i, i < number j A →
        ∃ idx : Grid.Cases j A, row j A i = some idx ∧
          let x := Grid.result A q idx.val
          let a := Grid.amount A q idx.val
          let k := (run hj ha idx).k + offset
          let bp := Request.pair hj ha idx offset floor
          floor ≤ bp.1 ∧ floor ≤ bp.2 ∧
          ∃ l f, readBoth j A i offset floor d =
            some ⟨⟨k,bp.1,bp.2,l,.high f,true⟩,x,a,n⟩ ∧
            Certificate.check (prefixAt bp.2) l = true ∧
            Peak.paid (Grid.orders hj ha idx (table j A).book) k bp.1 bp.2 l = true ∧
            x ∈ Grid.stationsFor A q (base j A) (length j A) idx.val.1 ∧
            (threshold j A n).le a = false ∧
            a.val < limitAt q (base j A) (length j A) := by
  obtain ⟨n,hn,hmin,hacc,earlier,lo,hi⟩ := accurate hj ha d
  refine ⟨n,hn,hmin,earlier,lo,hi,?_⟩
  intro i hit
  have h : i < (list (domain j A)).length := by rw [size]; exact hit
  let idx : Grid.Cases j A := (list (domain j A))[i]
  have at_i : row j A i = some idx := List.getElem?_eq_getElem h
  obtain ⟨left,right,l,f,got,cert,cost⟩ := delivered hj ha idx at_i offset floor
  obtain ⟨e,ok,test,bound⟩ := accepted_row hj ha idx at_i hacc
  refine ⟨idx,at_i,left,right,l,f,?_,cert,cost,ok,test,bound⟩
  rw [readBoth,got,e,hn]; rfl

end ResidueGrowth.Ordinary.Listing
