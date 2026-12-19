import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A translated interval is represented by a difference of two finite
Poisson sums at order k. The first and second arguments are the starting
point and the interval length in the scaled logarithmic coordinate. -/

noncomputable section
open Real Finset Filter
namespace Disk

def atom (y : ℝ) (i : ℕ) := exp (-y) * (y^i / i.factorial)
def cut (y : ℝ) (k : ℕ) := ∑ i ∈ range (k+1), atom y i
def win (u d : ℝ) (k : ℕ) := cut u k - cut (u+d) k

lemma gen (y r : ℝ) : HasSum (fun i => atom y i * r^i) (exp ((r-1)*y)) := by
  have e := (NormedSpace.expSeries_div_hasSum_exp (y*r)).mul_left (exp (-y))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -y+y*r=(r-1)*y by ring] at e
  convert e using 1; funext i; unfold atom; rw [mul_pow]; ring

lemma atom_nn {y : ℝ} (hy : 0 ≤ y) (i : ℕ) : 0 ≤ atom y i := by
  unfold atom; positivity

lemma cut_le {y : ℝ} (hy : 0 ≤ y) (k : ℕ) : cut y k ≤ 1 := by
  have e : HasSum (atom y) 1 := by simpa using gen y 1
  exact sum_le_hasSum _ (fun i _ => atom_nn hy i) e

lemma cut_nn {y : ℝ} (hy : 0 ≤ y) (k : ℕ) : 0 ≤ cut y k :=
  sum_nonneg fun i _ => atom_nn hy i

lemma atom_add (u d : ℝ) (i : ℕ) :
    atom (u+d) i = ∑ j ∈ range (i+1), atom u j * atom d (i-j) := by
  simp only [atom, neg_add, exp_add, add_pow, Finset.sum_div, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have le : j ≤ i := by have := mem_range.mp hj; omega
  have h : (i.choose j : ℝ) * j.factorial * (i-j).factorial = i.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  field_simp
  rw [← h]
  ring

lemma add_cut (u d : ℝ) (k : ℕ) :
    cut (u+d) k = ∑ i ∈ range (k+1), atom u i * cut d (k-i) := by
    induction k with
    | zero => simp [cut, atom_add]
    | succ k ih =>
      rw [show cut (u+d) (k+1) = cut (u+d) k + atom (u+d) (k+1) by
        simp only [cut,sum_range_succ], ih, atom_add]
      rw [sum_range_succ (fun i => atom u i * atom d (k+1-i)),
          sum_range_succ (fun i => atom u i * cut d (k+1-i)), ← add_assoc,
          ← sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro i hi
        rw [← mul_add, show k+1-i=k-i+1 by have := mem_range.mp hi; omega]
        simp only [cut, sum_range_succ]
      · simp [cut]

lemma decreasing {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (k : ℕ) :
    cut (u+d) k ≤ cut u k := by
  rw [add_cut]
  apply sum_le_sum
  exact fun i _ => mul_le_of_le_one_right (atom_nn hu i) (cut_le hd _)

lemma win_nn {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (k : ℕ) : 0 ≤ win u d k :=
  sub_nonneg.mpr (decreasing hu hd k)

end Disk
