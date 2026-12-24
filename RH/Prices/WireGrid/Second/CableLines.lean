module
public import RH.Prices.WireGrid.Second.CableSlots

/-! Keep one copy for each permutation of the slots. The copy used at
the next cell is fixed before projecting to a column. Travel along one
direction at a time. Different directions need not commute. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace FiniteStock.Shifts.Second.Cable
variable {ι I : Type} [Fintype ι] [Nonempty ι] {m n : ℕ}

def advance (e : ι × ι) (i : Fin m) : Equiv.Perm (Perms ι m) :=
  Equiv.mulRight (Equiv.swap special (.inl (e,i)))

lemma column_swap (R : Chart ι I n) (e : ι × ι) (j : Face e m) (i : Fin m) :
    ∀ q, column R (line e j i.castSucc) (R.right e) q =
      column R (line e j i.succ) (R.left e) (Equiv.swap special (.inl (e,i)) q) := by
  intro q
  by_cases hs : q = special
  · subst q
    rw [Equiv.swap_apply_left]
    simp [column,special,fill,line]
  by_cases hq : q = .inl (e,i)
  · subst q
    rw [Equiv.swap_apply_right]
    simp [column,special,fill,line]
  rw [Equiv.swap_apply_of_ne_of_ne hs hq]
  simp only [column,ite_eq_right hs]
  rcases q with ⟨d,k⟩|d
  · by_cases he : d = e
    · subst d
      have ne : k.val ≠ i.val := fun h => hq (by rw [Fin.ext h])
      simp [fill,line,show k.val < i.val+1 ↔ k.val < i.val by omega]
    simp [fill,line,he]
  rfl

lemma joint (R : Chart ι I n) (e : ι × ι) (j : Face e m) (i : Fin m) (π : Perms ι m) :
    site R (line e j i.castSucc,π) (R.right e) =
      site R (line e j i.succ,advance e i π) (R.left e) := by
  funext p
  have eq : (advance e i π).symm p = Equiv.swap special (.inl (e,i)) (π.symm p) := by
    apply (advance e i π).injective
    rw [Equiv.apply_symm_apply]
    change p = π (Equiv.swap special (.inl (e,i)) (Equiv.swap special (.inl (e,i)) (π.symm p)))
    rw [Equiv.swap_apply_self,Equiv.apply_symm_apply]
  simpa only [site,eq] using column_swap R e j i (π.symm p)

def route (e : ι × ι) : Fin (m+1) → Equiv.Perm (Perms ι m) :=
  Fin.induction (motive:=fun _ => Equiv.Perm (Perms ι m))
    (Equiv.refl _) (fun i g => g.trans (advance e i))

omit [Fintype ι] in
lemma route_step (e : ι × ι) (i : Fin m) (π : Perms ι m) :
    route e i.succ π = advance e i (route e i.castSucc π) := by
  rw [route, Fin.induction_succ]
  rfl

lemma linked (S : Type) (R : Chart ι I n) (e : ι × ι) (j : Face e m) (π : Perms ι m)
    (i : Fin m) :
    put S R (line e j i.castSucc,route e i.castSucc π) (R.right e) =
    put S R (line e j i.succ,route e i.succ π) (R.left e) := by
  rw [route_step]
  exact congrArg Sum.inr (joint R e j i _)

end FiniteStock.Shifts.Second.Cable
end
