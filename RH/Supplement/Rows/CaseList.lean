import RH.IntegerTest.Assembly.DirectClock

/-! Enumerating the complete input and output domains.
A request refers to an interval table by its zero-based index in an ordered list.
The order uses the natural number code of the table, not a choice of ordering. -/
namespace ResidueGrowth.Ordinary.Listing
open OAI.NumberTheory.ExtendedRiemannHypothesis ExactPrice

section Enumeration
variable {X : Type} [Encodable X]

@[instance_reducible] private def rank : LinearOrder X :=
  LinearOrder.lift' Encodable.encode Encodable.encode_injective

def list (s : Finset X) : List ↥s :=
  let _ : LinearOrder X := rank
  s.attach.sort (· ≤ ·)

theorem contains (s : Finset X) (x : ↥s) : x ∈ list s := by
  let _ : LinearOrder X := rank
  exact (Finset.mem_sort _).mpr (Finset.mem_attach _ _)

theorem once (s : Finset X) : (list s).Nodup := by
  let _ : LinearOrder X := rank
  exact Finset.sort_nodup _ _

theorem size (s : Finset X) : (list s).length = s.card := by
  let _ : LinearOrder X := rank
  simp only [list,Finset.length_sort,Finset.card_attach]

def look (s : Finset X) (i : ℕ) : Option ↥s := (list s)[i]?

theorem located (s : Finset X) (x : ↥s) : ∃ i < s.card, look s i = some x := by
  obtain ⟨i,rfl⟩ := List.get_of_mem (contains s x)
  exact ⟨i, (size s) ▸ i.isLt, List.getElem?_eq_getElem i.isLt⟩

theorem outside (s : Finset X) {i : ℕ} (hi : s.card ≤ i) : look s i = none :=
  List.getElem?_eq_none (by rwa [size s])
end Enumeration

def domain (j A : ℕ) := Grid.inputs A (base j A) (length j A) (start j A)
def number (j A : ℕ) := (domain j A).card

def row (j A i : ℕ) : Option (Grid.Cases j A) := look (domain j A) i

theorem covers {j A : ℕ} (x : Grid.Cases j A) :
    ∃ i < number j A, row j A i = some x := located (domain j A) x

theorem stops {j A i : ℕ} (h : number j A ≤ i) : row j A i = none :=
  outside (domain j A) h

end ResidueGrowth.Ordinary.Listing
