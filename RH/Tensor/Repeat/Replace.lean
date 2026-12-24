module
public import RH.Tensor.Repeat.Products
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace TensorBlocks

open Finset
variable {I J K D : Type} [Fintype I] [Fintype K] [DecidableEq K]

/-- At the least possible number of exceptional positions for a nonzero value,
adding any combination of the supply to each exception does not change the test. -/
lemma replace [Fintype J] {P : ℤ} (f : (K → I) → ℤ) (s : Finset K)
    (U V : K → I → ℤ) (Y : J → I → ℤ) (y : K → J)
    (b : K → J → ℤ) (rel : ∀ i x, V i x = P * U i x + ∑ j, b i j * Y j x)
    (earlier : ∀ t : Finset K, t.card < s.card → ∀ z : K → J,
      ev f (mix t U (Y ∘ z)) = 0) :
    ev f (mix s V (Y ∘ y)) = P ^ s.card * ev f (mix s U (Y ∘ y)) := by
  let c (i : K) (j : Option J) : ℤ :=
    j.elim (if i ∈ s then P else 1) (fun j => if i ∈ s then b i j else 0)
  let g (i : K) (j : Option J) : I → ℤ :=
    j.elim (mix s U (Y ∘ y) i) Y
  have eq : mix s V (Y ∘ y) = fun i x => ∑ j, c i j * g i j x := by
    funext i x
    rw [Fintype.sum_option]
    by_cases hi : i ∈ s <;> simp [mix,c,g,hi,rel]
  rw [eq, multi, sum_eq_single (fun _ => none)]
  · change (∏ i, if i ∈ s then P else 1) * ev f (mix s U (Y ∘ y)) = _
    rw [product_mem]
  · intro t _ ht
    by_cases h : ∃ i, i ∉ s ∧ t i ≠ none
    · obtain ⟨i,hi,hj⟩ := h
      obtain ⟨j,hj⟩ := Option.ne_none_iff_exists.mp hj
      exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (by simp [c,← hj,hi])) _
    push Not at h
    let z (i : K) := (t i).getD (y i)
    let s' := s.filter fun i => t i = none
    have hs : s'.card < s.card := by
      apply card_lt_card
      refine ⟨filter_subset .., fun sub => ht ?_⟩
      funext i
      by_cases hi : i ∈ s
      · exact (mem_filter.mp (sub hi)).2
      · exact h i hi
    have hw : (fun i => g i (t i)) = mix s' U (Y ∘ z) := by
      funext i
      by_cases hi : i ∈ s
      · cases hj : t i <;> simp [g,z,mix,s',hj,hi]
      · simp [g,z,mix,s',h i hi,hi]
    rw [hw, earlier s' hs z, mul_zero]
  · simp

lemma van_bound {P F B D : ℤ} (hp : 0 < P) (hF : 0 ≤ F) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (f : (K → I) → ℤ) (hf : ∀ t, |f t| ≤ D)
    (s : Finset K) (U V Y : K → I → ℤ)
    (vsize : ∀ i, F * size (V i) ≤ P) (ysize : ∀ i, size (Y i) ≤ B)
    (scaled : ev f (mix s V Y) = P ^ s.card * ev f (mix s U Y))
    (hne : ev f (mix s U Y) ≠ 0) : F ^ s.card ≤ D * B ^ Fintype.card K := by
  have hb : 0 ≤ B := by omega
  have hs : F ^ s.card * (∏ i, size (mix s V Y i)) ≤ P ^ s.card * B ^ Fintype.card K := by
    rw [← product_mem, ← product_mem s P, ← card_univ, ← prod_const, ← prod_mul_distrib,
      ← prod_mul_distrib]
    apply prod_le_prod₀
    · exact fun i _ => mul_nonneg (by split <;> positivity) (size_nn _)
    intro i _
    by_cases hi : i ∈ s
    · simp only [mix,hi,ite_true]
      exact (vsize i).trans (le_mul_of_one_le_right hp.le hB)
    · simpa [mix,hi] using ysize i
  apply (mul_le_mul_iff_right₀ (pow_pos hp s.card)).mp
  calc
    _ ≤ |ev f (mix s V Y)| * F ^ s.card := by
      rw [scaled, abs_mul, abs_of_pos (pow_pos hp _)]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (Int.one_le_abs hne)) (pow_nonneg hF _)
    _ ≤ (D * ∏ i, size (mix s V Y i)) * F ^ s.card :=
      mul_le_mul_of_nonneg_right (ev_bound _ hf _) (pow_nonneg hF _)
    _ = D * (F ^ s.card * ∏ i, size (mix s V Y i)) := by ring
    _ ≤ D * (P ^ s.card * B ^ Fintype.card K) := mul_le_mul_of_nonneg_left hs hD
    _ = _ := by ring

end TensorBlocks
