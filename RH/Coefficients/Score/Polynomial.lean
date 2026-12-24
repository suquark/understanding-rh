-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.MvPolynomial.Rename

/-! A linear cost on the exponents gives a nonarchimedean norm bound.
Negative entries are allowed. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score
open MvPolynomial
variable {K X Y : Type} [Field K] {v : AbsoluteValue K ℝ}

def cost (ρ : X → ℝ) (d : X →₀ ℕ) : ℝ := d.sum (fun i n => (n:ℝ) * ρ i)
variable {ρ : X → ℝ} {π : Y → ℝ}
@[simp] theorem cost_zero (ρ : X → ℝ) : cost ρ 0 = 0 := by simp [cost]
@[simp] theorem cost_single (ρ : X → ℝ) (x : X) (n : ℕ) :
    cost ρ (Finsupp.single x n) = n * ρ x := by
  simp [cost,Finsupp.sum_single_index]
@[simp] theorem cost_add (ρ : X → ℝ) (d e : X →₀ ℕ) :
    cost ρ (d+e) = cost ρ d + cost ρ e := by
  classical
  unfold cost
  apply Finsupp.sum_add_index <;> intros <;> simp [add_mul]

theorem cost_rename {f : X → Y} (hf : ∀ i, π (f i) = ρ i) (d : X →₀ ℕ) :
    cost π (Finsupp.mapDomain f d) = cost ρ d := by
  rw [cost, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp [cost,hf]

def Pays (v : AbsoluteValue K ℝ) (ρ : X → ℝ) (a : ℝ) (f : MvPolynomial X K) : Prop :=
  ∀ d, v (lcoeff K d f) ≤ Real.exp (cost ρ d-a)
namespace Pays
variable {f g : MvPolynomial X K} {a b : ℝ}

private theorem add_bound (hv : IsNonarchimedean v) {ι : Type*} {j : ι → K}
    (s : Finset ι) {x : ℝ} (h : ∀ i ∈ s, v (j i) ≤ Real.exp x) :
    v (∑ i ∈ s, j i) ≤ Real.exp x :=
  Finset.sum_induction j (fun x' => v x' ≤ Real.exp x)
    (fun a b ha hb => (hv a b).trans (max_le ha hb)) (by rw [map_zero]; exact (Real.exp_pos _).le) h

theorem one : Pays v ρ 0 (1 : MvPolynomial X K) := by
  classical
  intro d
  rw [lcoeff_apply,coeff_one]
  split
  · subst_vars; simp
  · rw [map_zero]; exact (Real.exp_pos _).le

theorem variable_pay (x : X) : Pays v ρ (ρ x) (MvPolynomial.X x) := by
  classical
  intro d
  rw [lcoeff_apply,coeff_X]
  split
  · subst_vars; simp
  · rw [map_zero]; exact (Real.exp_pos _).le

theorem add (hv : IsNonarchimedean v) (hf : Pays v ρ a f) (hg : Pays v ρ a g) :
    Pays v ρ a (f+g) := by
  intro d
  rw [map_add]
  exact (hv _ _).trans (max_le (hf _) (hg _))

theorem mul (hv : IsNonarchimedean v) (hf : Pays v ρ a f) (hg : Pays v ρ b g) :
    Pays v ρ (a+b) (f*g) := by
  classical
  intro d
  rw [lcoeff_apply,coeff_mul]
  refine add_bound hv _ fun i hi => ?_
  have h := Finset.mem_antidiagonal.mp hi
  rw [map_mul,← h,cost_add,add_sub_add_comm,Real.exp_add]
  exact mul_le_mul (hf _) (hg _) (v.nonneg _) (Real.exp_pos _).le

theorem pow (hv : IsNonarchimedean v) (hf : Pays v ρ a f) (n : ℕ) :
    Pays v ρ (n*a) (f^n) := by
  induction n with
  | zero => simpa using (one (ρ:=ρ) (v:=v))
  | succ n ih => simpa [pow_succ,add_mul] using ih.mul hv hf

theorem rename (hv : IsNonarchimedean v) (hf : Pays v ρ a f)
    {j : X → Y} (hj : ∀ x, π (j x) = ρ x) : Pays v π a (MvPolynomial.rename j f) := by
  intro d
  classical
  rw [MvPolynomial.as_sum f,map_sum,map_sum]
  refine add_bound hv _ fun i _ => ?_
  rw [rename_monomial,lcoeff_apply,coeff_monomial]
  split
  · subst d
    rw [cost_rename hj]
    exact hf i
  rw [map_zero]
  exact (Real.exp_pos _).le

end Pays
end OAI.NumberTheory.ExtendedRiemannHypothesis.Score
end
