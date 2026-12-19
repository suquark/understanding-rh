module
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic

namespace OAI.NumberTheory

/-- At depth zero allow each entry and zero. A binary addition raises the
depth by one. Labelling entries by distinct bit strings therefore suffices. -/
public theorem sum_depth {A I : Type*} [AddCommMonoid A] [Fintype I]
    (P : ℕ → A → Prop) (step : ∀ d a b, P d a → P d b → P (d+1) (a+b))
    (f : I → A) {n : ℕ} (fit : Fintype.card I ≤ 2^n)
    (pad : P 0 0) (cap : ∀ i, P 0 (f i)) : P n (∑ i, f i) := by
  classical
  have words (b : ℕ) (u : (Fin b → Bool) → A) (ok : ∀ i, P 0 (u i)) : P b (∑ i, u i) := by
    induction b with
    | zero =>
      rw [Fintype.sum_eq_single (fun _ => false) (fun j h => False.elim (h (Subsingleton.elim ..)))]
      exact ok _
    | succ b ih =>
      let e := Fin.consEquiv (fun _ : Fin (b+1) => Bool)
      rw [← Equiv.sum_comp e u,Fintype.sum_prod_type,Fintype.sum_bool]
      exact step b _ _ (ih (fun j => u (e (true,j))) (fun j => ok _))
        (ih (fun j => u (e (false,j))) (fun j => ok _))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin n → Bool) by simpa using fit)
  let t (i : Fin n → Bool) := ∑ j, if e j = i then f j else 0
  have eq : ∑ i, t i = ∑ j, f j := by unfold t; rw [Finset.sum_comm]; simp
  rw [← eq]
  refine words n t ?_
  intro i
  by_cases hit : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hit
    simpa [t] using cap j
  have zero : t i = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right (fun a => hit ⟨j,a⟩)
  exact zero.symm ▸ pad

end OAI.NumberTheory
