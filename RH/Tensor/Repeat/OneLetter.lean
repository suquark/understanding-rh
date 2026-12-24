module
public import RH.Tensor.Repeat.Products
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace TensorBlocks

open Finset
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {X : I → ℤ} {Y : J → I → ℤ} {h : ℤ}

lemma has_supply (hh : 1 ≤ h) (hne : X ≠ 0)
    (test : ∀ f : I → ℤ, (∀ i, |f i| ≤ h) →
      (∀ j, f ⬝ᵥ Y j = 0) → f ⬝ᵥ X = 0) :
    ∃ j i, Y j i ≠ 0 := by
  by_contra! hzero
  apply hne
  funext i
  have hv := test (Pi.single i 1)
    (fun k => by by_cases h : k = i <;> simp [h] <;> omega)
    (fun j => by simp [dotProduct,Pi.single_apply,hzero])
  simpa [dotProduct,Pi.single_apply] using hv

lemma one_letter [Subsingleton J] (j : J) (i : I) (hn : Y j i ≠ 0)
    (small : ∀ z, |Y j z| ≤ h)
    (test : ∀ f : I → ℤ, (∀ i, |f i| ≤ h) →
      (∀ j, f ⬝ᵥ Y j = 0) → f ⬝ᵥ X = 0)
    (f : (K → I) → ℤ) (hv : ev f (fun _ => Y j) = 0) :
    ev f (fun _ => X) = 0 := by
  have hratio (z : I) : Y j i * X z = X i * Y j z := by
    by_cases hz : z = i
    · subst z; exact mul_comm ..
    let g : I → ℤ := Pi.single z (Y j i) - Pi.single i (Y j z)
    have row (v : I → ℤ) : g ⬝ᵥ v = Y j i * v z - Y j z * v i := by
      simp [g,dotProduct,Pi.single_apply,sub_mul,sum_sub_distrib]
    have bg (a : I) : |g a| ≤ h := by
      by_cases ha : a = z
      · simpa [g,ha,Pi.single_apply,hz] using small i
      by_cases hb : a = i
      · simpa [g,hb,Pi.single_apply,Ne.symm hz] using small z
      have : 0 ≤ h := (abs_nonneg _).trans (small z)
      simpa [g,ha,hb,Pi.single_apply] using this
    have hg : g ⬝ᵥ X = 0 := test g bg fun k => by
      rw [Subsingleton.elim k j, row, mul_comm, sub_self]
    rw [row] at hg
    exact (sub_eq_zero.mp hg).trans (mul_comm ..)
  have he : (Y j i)^Fintype.card K * ev f (fun _ => X) =
            (X i)^Fintype.card K * ev f (fun _ => Y j) := by
    unfold ev dotProduct word
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro t _
    rw [mul_left_comm, mul_left_comm ((X i)^_), ← card_univ,
      ← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    simp only [hratio]
  rw [hv,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn)

omit [DecidableEq I] in
lemma zero_letter [Nonempty K] (f : (K → I) → ℤ) :
    ev f (fun _ => (0 : I → ℤ)) = 0 := by
  simp [ev,dotProduct,word]

end TensorBlocks
