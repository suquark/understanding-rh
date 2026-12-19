module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Sum
public import RH.Tensor.Cost.Retract

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open Filter Topology
open scoped Classical Pointwise
variable {K S S' I X : Type} [Field K]

lemma Menu.mem_sup' {J : Type*} {s : Finset J} (hs : s.Nonempty)
    {f : J → Menu K S} {x : Obj K S} :
    x ∈ s.sup' hs f ↔ ∃ i ∈ s, x ∈ f i := by
  constructor
  · refine Finset.sup'_induction hs f (p := fun m => x ∈ m → ∃ i ∈ s, x ∈ f i) ?_ ?_
    · exact fun _ a _ b => Or.rec a b
    · exact fun i hi hx => ⟨i,hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    exact (Menu.le_iff.mp (Finset.le_sup' f hi)) hx

namespace Menu

def Atom (i : Menu K S) := ∃ x : Obj K S, ∃ h, i = single x h
def Trade (i : Menu K S) (t : Finset (Menu K S)) :=
  ∃ ht : t.Nonempty, R i (t.sup' ht id)

lemma atom {x : Obj K S} (h : x ≠ 0) : Atom (single x h) := ⟨x,h,rfl⟩

lemma atom_mul {i j : Menu K S} (hi : Atom i) (hj : Atom j) : Atom (i*j) := by
  obtain ⟨x,hx,rfl⟩ := hi
  obtain ⟨y,hy,rfl⟩ := hj
  exact ⟨_,_,(single_mul hx hy).symm⟩

lemma atom_pow {i : Menu K S} (hi : Atom i) (n : ℕ) : Atom (i^n) := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨1,one_ne_zero,rfl⟩
  | succ n ih => rw [pow_succ]; exact atom_mul ih hi

end Menu
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
