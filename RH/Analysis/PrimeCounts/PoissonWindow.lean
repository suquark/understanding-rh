-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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

lemma cut_deriv (x : ℝ) (k : ℕ) :
    HasDerivAt (fun z => cut z k) (-atom x k) x := by
  induction k with
  | zero =>
    simpa [cut,atom] using (hasDerivAt_id' x).neg.exp
  | succ n ih =>
    have e : HasDerivAt (fun z => atom z (n+1)) (atom x n - atom x (n+1)) x := by
      convert (hasDerivAt_id' x).neg.exp.mul
        (((hasDerivAt_id' x).pow (n+1)).div_const ((n+1).factorial:ℝ)) using 1
      · rfl
      simp only [atom,Nat.factorial_succ, Pi.neg_apply, Pi.pow_apply,Nat.succ_sub_one]
      push_cast
      field_simp
      ring
    simpa only [cut, sum_range_succ,show -atom x n + (atom x n-atom x (n+1)) =
       -atom x (n+1) by ring] using ih.fun_add e

/-- Keep term k at exp v. The case v = 0 also bounds the ordinary slope. -/
lemma atom_tilt {y : ℝ} (hy : 0 ≤ y) (v : ℝ) (k : ℕ) :
    atom y k ≤ exp ((exp v-1)*y-k*v) := by
  rw [exp_sub,exp_nat_mul,le_div_iff₀ (by positivity)]
  exact (single_le_sum (f:=fun i => atom y i * (exp v)^i)
    (fun i _ => mul_nonneg (atom_nn hy _) (by positivity)) (mem_range.mpr (Nat.lt_succ_self k))).trans
    (sum_le_hasSum _ (fun i _ => mul_nonneg (atom_nn hy _) (by positivity)) (gen y (exp v)))

/-- One point of the interval gives both signs and the estimate for either tail. -/
lemma win_at {u d : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    ∃ y ∈ Set.Icc u (u+d), win u d k = d * atom y k := by
  rcases hd.eq_or_lt with h | h
  · subst d
    exact ⟨u, by simp, by simp [win]⟩
  obtain ⟨y,hy,e⟩ := exists_hasDerivAt_eq_slope (fun t => cut t k) (fun t => -atom t k)
    (show u < u+d by linarith) (fun t _ => (cut_deriv t k).continuousAt.continuousWithinAt)
    (fun t _ => cut_deriv t k)
  rw [add_sub_cancel_left, eq_div_iff h.ne'] at e
  exact ⟨y,Set.Ioo_subset_Icc_self hy, by unfold win; linarith⟩

lemma win_nn {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (k : ℕ) : 0 ≤ win u d k := by
  obtain ⟨y,hy,e⟩ := win_at (u:=u) hd k
  rw [e]
  exact mul_nonneg hd (atom_nn (hu.trans hy.1) k)

lemma decreasing {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (k : ℕ) :
    cut (u+d) k ≤ cut u k := sub_nonneg.mp (win_nn hu hd k)

end Disk
