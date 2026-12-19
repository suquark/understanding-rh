module
public import RH.Supplement.PrimeOrder.OrderedBends

/-! Install each block once, oldest first. For each block keep a page
with its new rows expanded. The next block uses the unexpanded rows.
Pages are returned in the original order, newest first. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels High Primes
open High.History ExactPrice.Temperatures
namespace ExactPrice.Offset.Serial

variable {L : Type} {n : ℕ} (base : FiniteSlopes.Sheet L) (A : ℕ) (y : Fin n → L → ℤ)
    (book : Book) (N : ℕ)

def scan : List BlockData → FiniteSlopes.Sheet L × List (FiniteSlopes.Sheet L)
  | [] => (base, [])
  | a :: rows =>
    let prev := scan rows
    let x := Levels.fresh A y a
    (Levels.append prev.1 x, Levels.append prev.1 (expandAt x book N) :: prev.2)

def all := (scan base A y book N (blocks book)).2

theorem installed (rows : List BlockData) :
    (scan base A y book N rows).1 = Levels.install A y base rows := by
  induction rows with
  | nil => rfl
  | cons a rows ih => simp only [scan,Levels.install,ih]

theorem locate {batch : Block} {past : Hist} (mem : List.IsSuffix (batch :: past) book.hist) :
    ∃ a rows, List.IsSuffix (a :: rows) (blocks book) ∧ a.batch = batch ∧ rows.map BlockData.batch = past := by
  rw [← blocks_hist] at mem
  obtain ⟨l,hl,eq⟩ := List.suffix_map_iff.mp mem
  obtain ⟨a,rows,rfl,first,rest⟩ := List.map_eq_cons_iff.mp eq.symm
  exact ⟨a,rows,hl,first,rest⟩

theorem contains (a : BlockData) (rows : List BlockData)
    (mem : List.IsSuffix (a :: rows) (blocks book)) :
    Levels.append (Levels.install A y base rows) (expandAt (Levels.fresh A y a) book N)
      ∈ all base A y book N := by
  obtain ⟨front,e⟩ := mem
  unfold all
  rw [← e]
  clear e
  induction front with
  | nil =>
    simp only [List.nil_append,scan,installed]
    exact List.mem_cons_self
  | cons s ss ih =>
    simp only [List.cons_append,scan]
    exact List.mem_cons_of_mem _ ih

end ExactPrice.Offset.Serial
end
