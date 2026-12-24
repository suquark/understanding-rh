-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.WireGrid.Second.ShiftArmSum

/-! A permutation sends a slot to its column. We keep the full ordered list
at each auxiliary site, so the same projection acts on its entire tensor. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace FiniteStock.Shifts.Second.Cable

abbrev Perms (ι : Type) (m : ℕ) := Equiv.Perm (Slot ι m)
abbrev Copy (ι : Type) (m : ℕ) := Cell ι m × Perms ι m
abbrev Y (ι I : Type) (m : ℕ) := Slot ι m → Option I

variable {ι I S : Type} [Fintype ι] [Nonempty ι] {m n : ℕ}

def site (R : Chart ι I n) (c : Copy ι m) (x : I) : Y ι I m :=
  fun p => column R c.1 x (c.2.symm p)

def put (S : Type) (R : Chart ι I n) (c : Copy ι m) (x : I) : S ⊕ Y ι I m :=
  .inr (site R c x)

def χ (f : Base ι I → S) (p : Slot ι m) : S ⊕ Y ι I m → S :=
  Sum.elim id (fun col => f (.inl (col p)))

lemma value (f : Base ι I → S) (R : Chart ι I n) (c : Copy ι m) (x : I) (p : Slot ι m) :
    χ f p (put S R c x) = f (.inl (site R c x p)) := rfl

lemma active (f : Base ι I → S) (R : Chart ι I n) (c : Copy ι m) {p : Slot ι m}
    (h : p = c.2 special) :
    χ f p ∘ put S R c = fun i => f (.inl (some i)) := by
  funext i
  simp only [Function.comp_apply,value,site,h,Equiv.symm_apply_apply,column,ite_true]

lemma idle (f : Base ι I → S) (R : Chart ι I n) (c : Copy ι m) {p : Slot ι m}
    (h : p ≠ c.2 special) :
    ∃ s : S, χ f p ∘ put S R c = fun _ => s := by
  have ne : c.2.symm p ≠ special := fun eq => h (by rw [← eq,Equiv.apply_symm_apply])
  refine ⟨f (.inl (fill R c.1 (c.2.symm p))),?_⟩
  funext i
  simp only [Function.comp_apply,value,site,column,ite_eq_right ne]

lemma site_sum (R : Chart ι I n) (A : Arms ι I) (c : Cell ι m) (π : Perms ι m)
    (x : I) (v : Far.End ι) :
    ∑ p, (A.rho (site R (c,π) x p) v : ℝ) = arm R A c x v :=
  π.symm.sum_comp (fun q => (A.rho (column R c x q) v : ℝ))

end FiniteStock.Shifts.Second.Cable
end
