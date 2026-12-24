module
public import RH.Tensor.Duality.Separation
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace TensorBlocks

open Finset
variable {I J K D : Type} [Fintype I] [Fintype K] [DecidableEq K]

section
variable [Fintype J]

/-- The integer division lemma. The same coefficients serve all coordinates.
No bound on the number of columns is required. -/
theorem finite_lift (h S : ℕ) (hh : 2 ≤ h) (hs : 0 < S)
    (X : I → ℤ) (Y : J → I → ℤ)
    (small : ∀ j, ∑ i, |Y j i| ≤ (S:ℤ))
    (test : ∀ f : I → ℤ, (∀ i, |f i| < (h:ℤ)) →
      (∀ j, f ⬝ᵥ Y j = 0) → f ⬝ᵥ X = 0)
    (a : ℤ) :
    ∃ (b : J → ℤ) (Z R : I → ℤ),
      (∀ j, 0 ≤ b j ∧ b j < ((h*S:ℕ):ℤ)) ∧
      (∀ i, a * X i = (∑ j, b j * Y j i) + ((h*S:ℕ):ℤ)*Z i + R i) ∧
      (∑ i, |R i| ≤ (Fintype.card I:ℤ)*S) ∧
      (∀ i, 2*|R i| ≤ ((h*S:ℕ):ℤ)) := by
  have hp : 0 < ((h*S:ℕ):ℤ) := by positivity
  obtain ⟨b,Z,R,bound,eq,sum,near⟩ :=
    OAI.NumberTheory.Transcendence.Tensor.Dual.finite_division Y X ((h*S:ℕ):ℤ) a hp h hh
      (fun j => by
        push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast small j) (by positivity))
      (fun f hf => test f fun i => by exact_mod_cast hf i)
  refine ⟨b,Z,R,bound,eq,?_,?_⟩
  · have hr : ∑ i, |(R i:ℝ)| ≤ (Fintype.card I:ℝ)*S := by
      apply sum.trans_eq
      have hpos : (0:ℝ) < h := by exact_mod_cast (show 0<h by omega)
      push_cast
      field_simp
    exact_mod_cast hr
  · intro i
    have hr : 2*|(R i:ℝ)| ≤ ((h*S:ℕ):ℝ) := by
      have a := near i
      rw [Int.cast_natCast] at a
      linarith
    exact_mod_cast hr

end

def word (w : K → I → ℤ) (t : K → I) : ℤ := ∏ i, w i (t i)
def ev (f : (K → I) → ℤ) (w : K → I → ℤ) : ℤ := f ⬝ᵥ word w
def size (X : I → ℤ) : ℤ := ∑ j, |X j|

lemma size_nn (X : I → ℤ) : 0 ≤ size X :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma multi [Fintype D] (f : (K → I) → ℤ) (c : K → D → ℤ) (g : K → D → I → ℤ) :
    ev f (fun i x => ∑ j, c i j * g i j x) =
    ∑ t : K → D, (∏ i, c i (t i)) * ev f (fun i => g i (t i)) := by
  simp only [ev, dotProduct, word, Fintype.prod_sum, prod_mul_distrib, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma ev_bound {B : ℤ} (f : (K → I) → ℤ) (hf : ∀ t, |f t| ≤ B)
    (w : K → I → ℤ) : |ev f w| ≤ B * ∏ i, size (w i) := by
  unfold ev dotProduct word size
  refine le_trans (abs_sum_le_sum_abs ..) ?_
  rw [Fintype.prod_sum, mul_sum]
  apply sum_le_sum
  intro t _
  rw [abs_mul, abs_prod]
  exact mul_le_mul_of_nonneg_right (hf t) (prod_nonneg fun _ _ => abs_nonneg _)

lemma ev_sum [Fintype D] (f : (K → I) → ℤ) (U : D → I → ℤ) :
    ev f (fun _ i => ∑ n, U n i) = ∑ t : K → D, ev f (fun i => U (t i)) := by
  simpa using multi f (fun _ _ => 1) (fun _ d => U d)

def mix (s : Finset K) (U Y : K → I → ℤ) (i : K) : I → ℤ :=
  if i ∈ s then U i else Y i

lemma ev_coord [DecidableEq I] [Nonempty I] (f : (K → I) → ℤ) (s : Finset K)
    (U Y : K → I → ℤ) (van : ∀ t : K → I,
      ev f (mix s (fun i => Pi.single (t i) 1) Y) = 0) :
    ev f (mix s U Y) = 0 := by
  let z := Classical.arbitrary I
  let c := fun i j => if i ∈ s then U i j else if j = z then (1:ℤ) else 0
  let g := fun i (j : I) => if i ∈ s then Pi.single j (1:ℤ) else Y i
  have h : mix s U Y = fun i x => ∑ j, c i j * g i j x := by
    funext i x
    by_cases hi : i ∈ s <;> simp [mix,c,g,hi,Pi.single_apply]
  rw [h, multi]
  apply sum_eq_zero
  intro t _
  exact mul_eq_zero_of_right _ (van t)

lemma product_mem (s : Finset K) (P : ℤ) :
    (∏ i, if i ∈ s then P else 1) = P ^ s.card := by
  rw [← prod_filter]
  have h : univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [h, prod_const]

end TensorBlocks
