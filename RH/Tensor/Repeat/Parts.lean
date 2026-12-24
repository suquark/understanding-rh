module
public import RH.Tensor.Repeat.Products
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace TensorBlocks

open Finset
variable {I J : Type} [Fintype I] [Fintype J]

private lemma step (h S : ℕ) (hh : 2 ≤ h) (hs : 0 < S)
    (X : I → ℤ) (Y : J → I → ℤ) (small : ∀ j, size (Y j) ≤ (S:ℤ))
    (test : ∀ f : I → ℤ, (∀ i, |f i| < (h:ℤ)) →
      (∀ j, f ⬝ᵥ Y j = 0) → f ⬝ᵥ X = 0)
    (a : ℕ) :
    ∃ (b : J → ℤ) (Z R : I → ℤ),
      (∀ i, (a:ℤ) * X i = (∑ j, b j * Y j i) + ((h*S:ℕ):ℤ)*Z i + R i) ∧
      size R ≤ (Fintype.card I:ℤ)*S ∧
      (a = 0 → ∀ i, Z i = 0) ∧ (a = h*S → ∀ i, Z i = X i) := by
  have hp : 0 < h*S := by positivity
  by_cases a0 : a = 0
  · subst a
    exact ⟨0,0,0,by simp,by simp [size]; positivity,by simp,by omega⟩
  by_cases aP : a = h*S
  · subst a
    exact ⟨0,X,0,by simp,by simp [size]; positivity,by omega,by simp⟩
  obtain ⟨b,Z,R,_,eq,bd,_⟩ := finite_lift h S hh hs X Y small test a
  exact ⟨b,Z,R,eq,bd,fun h0 => (a0 h0).elim,fun hP => (aP hP).elim⟩

/-- After clearing the common denominator, all estimates use integer vectors. -/
lemma parts (h S : ℕ) (hh : 2 ≤ h) (hs : 0 < S)
    (X : I → ℤ) (Y : J → I → ℤ) (small : ∀ j, size (Y j) ≤ (S:ℤ))
    (test : ∀ f : I → ℤ, (∀ i, |f i| < (h:ℤ)) →
      (∀ j, f ⬝ᵥ Y j = 0) → f ⬝ᵥ X = 0)
    (sx : size X ≤ (S:ℤ)) {F : ℤ} (hF : 0 ≤ F)
    (slack : F * (1 + 2 * Fintype.card I) ≤ (h:ℤ)) :
    ∃ (U V : Fin (h*S) → I → ℤ) (C : Fin (h*S) → J → ℤ),
      (∀ i, X i = ∑ a, U a i) ∧
      (∀ a i, V a i = ((h*S:ℕ):ℤ) * U a i + ∑ j, C a j * Y j i) ∧
      ∀ a, F * size (V a) ≤ ((h*S:ℕ):ℤ) := by
  choose b Z R eq bd a0 aP using step h S hh hs X Y small test
  let U (a : Fin (h*S)) (i : I) := Z (a.val+1) i - Z a.val i
  let V (a : Fin (h*S)) (i : I) := X i + R a.val i - R (a.val+1) i
  let C (a : Fin (h*S)) (j : J) := b (a.val+1) j - b a.val j
  refine ⟨U,V,C,?_,?_,?_⟩
  · intro i
    rw [show (∑ a, U a i) = _ from Fin.sum_univ_eq_sum_range
      (fun a => Z (a+1) i - Z a i) (h*S), sum_range_sub (fun a => Z a i),
      aP _ rfl, a0 _ rfl,sub_zero]
  · intro a i
    unfold U V C
    simp only [sub_mul, sum_sub_distrib]
    have e := eq (a.val+1) i
    rw [Nat.cast_add, Nat.cast_one] at e
    linear_combination e - eq a.val i
  · intro a
    have hv : size (V a) ≤ size X + size (R a.val) + size (R (a.val+1)) := by
      unfold size V
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun i _ => (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    have hv' : size (V a) ≤ (1 + 2 * (Fintype.card I:ℤ)) * S := by
      linarith only [hv,sx,bd a.val,bd (a.val+1)]
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hv' hF).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right slack (by positivity))

end TensorBlocks
