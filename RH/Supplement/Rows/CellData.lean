import RH.Supplement.Rows.CaseList

/-! A finite display of a row book. Each row is indexed by a letter of
its final finite alphabet. A low position includes its rule as well as
its integer signal. No test for equality of real points is needed. -/
namespace ResidueGrowth.Ordinary.Listing
open OAI.NumberTheory.ExtendedRiemannHypothesis
open DigitSum DigitLabels

structure Cell where
  columns : List (ExactSites.Coord × ℕ × ℕ)
  low : List (Finset ExactSites.Coord × ℚ × LowRule × ℤ)
  values : List (ℤ × ℤ)

variable {n : ℕ} (b : Packed n)

def alphabet : List b.E :=
  let _ := b.book.data.labels.eq
  b.book.data.labels.all.dedup

theorem alphabet_has (x : b.E) : x ∈ alphabet b := by
  let _ := b.book.data.labels.eq
  exact List.mem_dedup.mpr (b.book.data.labels.cover x)

theorem alphabet_once : (alphabet b).Nodup := by
  let _ := b.book.data.labels.eq
  exact List.nodup_dedup _

def cell (x : b.E) : Cell :=
  let a := b.book
  ⟨a.data.cols.map fun c => (c.grid,c.radix,(c.letter x).val),
    (List.finRange a.order.n).map fun i =>
      let r := a.order.enum i
      (a.points r,a.speed r,a.rule r,a.signal r x),
    (List.finRange n).map fun i => (a.output i x,a.acc i x)⟩

def atLetter (i : ℕ) : Option Cell := (alphabet b)[i]?.map (cell b)

theorem recover (x : b.E) :
    ∃ i < (alphabet b).length, atLetter b i = some (cell b x) := by
  obtain ⟨i,rfl⟩ := List.get_of_mem (alphabet_has b x)
  exact ⟨i,i.isLt,by rw [atLetter,List.getElem?_eq_getElem i.isLt]; rfl⟩

theorem low_complete (x : b.E) (r : b.I) :
    let a := b.book
    (a.points r,a.speed r,a.rule r,a.signal r x) ∈ (cell b x).low := by
  simp only [cell,List.mem_map]
  exact ⟨b.book.order.enum.symm r,List.mem_finRange _,by simp⟩

theorem high_complete (x : b.E) (i : Fin n) :
    ((cell b x).values)[i.val]? = some (b.book.output i x,b.book.acc i x) := by
  simp [cell,i.isLt]

theorem cols_complete (x : b.E) (c : Column b.E) (h : c ∈ b.book.data.cols) :
    (c.grid,c.radix,(c.letter x).val) ∈ (cell b x).columns :=
  List.mem_map.mpr ⟨c,h,rfl⟩

def readCell (j A i : ℕ) : Option Cell :=
  if 100000 ≤ j then
    if 0 < A then atLetter (table j A) i else none
  else none

theorem readCell_ok {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A)
    (x : (table j A).E) :
    ∃ i < (alphabet (table j A)).length,
      readCell j A i = some (cell (table j A) x) := by
  simpa only [readCell,ite_eq_left hj,ite_eq_left ha] using recover (table j A) x

end ResidueGrowth.Ordinary.Listing
