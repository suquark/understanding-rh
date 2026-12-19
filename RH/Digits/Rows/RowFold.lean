module
public import RH.Digits.Rows.RowJob
public import RH.Digits.Rows.RowStart

/-! There is no choice of alphabet during the fold. Each step pairs
the preceding letter with one fresh letter. Closing appends two
freely chosen vectors of residues to each letter. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open DigitLabels

structure Packed (n : ℕ) where
  E : Type
  I : Type
  book : RowBook E I n

structure Addend (n : ℕ) where
  E : Type
  I : Type
  job : RowJob E I n

namespace Packed
variable {n : ℕ}

def beginAt (q m pad n N : ℕ) [NeZero q] : Packed n :=
  ⟨_,_,RowBook.first q m pad n (fun z => (z.val:ℤ)) (ReadFrame.anchorsQ N)⟩

def join (a : Packed n) (d : Addend n) : Packed n :=
  ⟨_,_,d.job.attach a.book⟩

def close (a : Packed n) (q N : ℕ) [NeZero q] : Packed n :=
  let g := (Labels.modular (q^N)).vec n
  let copied := appendAxis a.book.data g N (left a.book.acc (fun z => (z.val:ℤ)))
  ⟨_,_,a.book.finalize copied Prod.fst⟩

def partialBook (a : Packed n) {count : ℕ} (f : Fin count → Addend n) (i : ℕ) : Packed n :=
  ((List.finRange count).take i).foldl (fun old j => old.join (f j)) a

theorem partial_zero (a : Packed n) {count : ℕ} (f : Fin count → Addend n) :
    a.partialBook f 0 = a := by simp [partialBook]

theorem partial_step (a : Packed n) {count : ℕ} (f : Fin count → Addend n)
    (i : ℕ) (h : i < count) :
    a.partialBook f (i+1) = (a.partialBook f i).join (f ⟨i,h⟩) := by
  unfold partialBook
  have hp : i < (List.finRange count).length := by simpa using h
  rw [List.take_add_one,List.getElem?_eq_getElem hp,List.foldl_append]
  simp

def run (q m pad n N : ℕ) [NeZero q] (f : Fin (N-m) → Addend n) : Packed n :=
  ((beginAt q m pad n N).partialBook f (N-m)).close q N

end Packed
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
