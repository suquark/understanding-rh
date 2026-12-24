-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.Compatibility.H17Triangle

/-! Each word of length |E| supplies a translate. For one fixed direction,
exchange that digit of the word with the running index of a short edge.
This is a bijection even when several words give the same displacement. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Words
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Filter
open Setting Real
open scoped Classical

variable {E : Type} [Fintype E] (l : E → Plane × Plane) {n : ℕ}
    (w : E → Fin n) (e : E)

def step := (l e).2 - (l e).1

def shift : Plane := ∑ i, (w i).val • step l i

def start : Plane := (l e).1 + ∑ i ∈ Finset.univ.erase e, (w i).val • step l i

def stop : Plane := start l w e + n • step l e

lemma first (i : Fin n) :
    (l e).1 + shift l (Function.update w e i) = start l w e + i.val • step l e := by
  rw [shift,← Finset.sum_erase_add _ _ (Finset.mem_univ e),Function.update_self,start,add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

lemma last (i : Fin n) :
    (l e).2 + shift l (Function.update w e i) = start l w e + (i.val+1) • step l e := by
  rw [succ_nsmul,← add_assoc,←first,step]
  abel

lemma ends {B S : Finset Plane} (inc : ∀ w : E → Fin n, ∀ i ∈ B, i + shift l w ∈ S)
    (old : (l e).1 ∈ B ∧ (l e).2 ∈ B) (hn : 0 < n) :
    start l w e ∈ S ∧ stop l w e ∈ S := by
  have a := inc (Function.update w e ⟨0,hn⟩) _ old.1
  have b := inc (Function.update w e ⟨n-1,Nat.sub_lt hn one_pos⟩) _ old.2
  rw [first] at a
  rw [last] at b
  exact ⟨by simpa using a,by simpa only [stop,show n-1+1=n by omega] using b⟩

lemma swap_sum (f : (E → Fin n) → ℝ) :
    ∑ w : E → Fin n, ∑ i : Fin n, f (Function.update w e i) = n*∑ w, f w := by
  let swap (x : (E → Fin n) × Fin n) := (Function.update x.1 e x.2, x.1 e)
  have hi : Function.Involutive swap := by
    rintro ⟨v,j⟩
    simp [swap,Function.update_idem]
  have h := Equiv.sum_comp (Equiv.ofBijective swap hi.bijective) (fun x => f x.1)
  change ∑ x : (E → Fin n) × Fin n, f (Function.update x.1 e x.2) = ∑ x : (E → Fin n) × Fin n, f x.1 at h
  simpa only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum] using h

variable {K : Subfield ℂ} [NumberField K] (d : Desk K) (Z : Kit K)

def short (u : d.PageData Z) := u.gap ((l e).1+shift l w) ((l e).2+shift l w)

lemma many (n : ℕ) (hn : 0 < n) :
    Under (d.requests Z) (fun u => ∑ w : E → Fin n, u.gap (start l w e) (stop l w e))
      (fun u => n*∑ w : E → Fin n, short l w e d Z u) := by
  have one (v : E → Fin n) :
      Under (d.requests Z) (fun u => u.gap (start l v e) (stop l v e))
        (fun u => ∑ j : Fin n, short l (Function.update v e j) e d Z u) := by
    simpa only [short,first,last,stop,←Fin.sum_univ_eq_sum_range] using
      d.steps Z (start l v e) (step l e) n hn
  have h := Under.total _ _ one
  apply h.amend
  intro u
  rw [swap_sum e (fun v => short l v e d Z u)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Words
end
