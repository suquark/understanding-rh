module
public import Supplement.Counting.Pass
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace TensorBlocks
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Finset
open scoped Classical

variable {K X : Type} [Field K] [Fintype X] {n c e k : ℕ}
  {u : X → K} {W : Finset (X → K)}

private lemma one_slot (f : (Fin k → X) → K) (w : Fin k → X → K) (i : Fin k) :
    ∃ g : X → K, ∀ y : X → K,
      f ⬝ᵥ tpi (fun j => if j = i then y else w j) = g ⬝ᵥ y := by
  let a (t : Fin k → X) := f t * ∏ j ∈ univ.erase i, w j (t j)
  refine ⟨fun x => ∑ t, if t i = x then a t else 0,?_⟩
  intro y
  unfold dotProduct
  simp only [sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun x t => (if t i = x then a t else 0) * y x)]
  apply sum_congr rfl
  intro t _
  rw [sum_eq_single (t i)]
  · rw [tpi_apply,← mul_prod_erase _ _ (mem_univ i)]
    have he : (∏ j ∈ univ.erase i, (if j = i then y else w j) (t j)) =
        ∏ j ∈ univ.erase i, w j (t j) := by
      exact prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]
    rw [he,ite_eq_left rfl,ite_eq_left rfl]
    unfold a
    ring
  · intro x _ hx; rw [ite_eq_right (Ne.symm hx),zero_mul]
  · simp

private lemma all_words (test : ∀ g : X → K, (∀ w ∈ W, g ⬝ᵥ w = 0) → g ⬝ᵥ u = 0)
    (f : (Fin k → X) → K) (van : ∀ w : Fin k → X → K,
      (∀ i, w i ∈ W) → f ⬝ᵥ tpi w = 0) : f ⬝ᵥ tpow u k = 0 := by
  suffices h : ∀ s : Finset (Fin k), ∀ w : Fin k → X → K, (∀ i ∉ s, w i ∈ W) →
      f ⬝ᵥ tpi (fun j => if j ∈ s then u else w j) = 0 by
    simpa [tpow] using h univ (fun _ => u) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using van
  | @insert i s hi ih =>
    intro w hw
    let b j := if j ∈ s then u else w j
    obtain ⟨g,hg⟩ := one_slot f b i
    have eu : (fun j => if j ∈ insert i s then u else w j) =
        fun j => if j = i then u else b j := by
      funext j
      by_cases hj : j = i <;> simp [b,hj]
    rw [eu,hg]
    apply test
    intro y hy
    let a j := if j = i then y else w j
    have ea : (fun j => if j = i then y else b j) =
        fun j => if j ∈ s then u else a j := by
      funext j
      by_cases hj : j = i <;> simp [a,b,hj,hi]
    rw [← hg,ea]
    apply ih
    intro j hj
    by_cases eq : j = i
    · simpa [a,eq] using hy
    · simpa [a,eq] using hw j (by simp [eq,hj])

lemma repeat_exact (hequiv : ¬ Nonempty (ℚ ≃+* K)) (h : Pass n c e u W) :
    Repeatable n c e u W := by
  intro k _
  let Z := univ.image fun t : Fin k → ↥W => tpi (fun i => (t i).val)
  refine ⟨Z,⟨?_,?_⟩,?_⟩
  · have hz : Z.card ≤ W.card ^ k := by
      unfold Z
      exact card_image_le.trans (by simp)
    apply (Nat.pow_le_pow_left hz e).trans
    rw [← pow_mul, mul_comm k e, pow_mul, mul_comm k n, pow_mul]
    exact Nat.pow_le_pow_left h.1 k
  · intro f _ van
    apply all_words (fun g => h.2 g fun _ E => (hequiv ⟨E⟩).elim) f
    intro w hw
    exact van _ (mem_image.mpr ⟨fun i => ⟨w i,hw i⟩,mem_univ _,rfl⟩)
  · intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact ⟨fun i => (w i).val,fun i => (w i).property,rfl⟩

end TensorBlocks
