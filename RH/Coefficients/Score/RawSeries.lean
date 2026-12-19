module
public import RH.Coefficients.Score.RawSlope
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-! A linear cost on the exponents gives a nonarchimedean norm bound.
Negative entries are allowed. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score
open MvPowerSeries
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

def Pays (v : AbsoluteValue K ℝ) (ρ : X → ℝ) (a : ℝ) (f : MvPowerSeries X K) : Prop :=
  ∀ d, v (coeff d f) ≤ Real.exp (cost ρ d-a)
namespace Pays
variable {f g : MvPowerSeries X K} {a b : ℝ}

private theorem add_bound (hv : IsNonarchimedean v) {ι : Type*} {j : ι → K}
    (s : Finset ι) {x : ℝ} (h : ∀ i ∈ s, v (j i) ≤ Real.exp x) :
    v (∑ i ∈ s, j i) ≤ Real.exp x :=
  Finset.sum_induction j (fun x' => v x' ≤ Real.exp x)
    (fun a b ha hb => (hv a b).trans (max_le ha hb)) (by rw [map_zero]; exact (Real.exp_pos _).le) h

theorem one : Pays v ρ 0 (1 : MvPowerSeries X K) := by
  classical
  intro d
  rw [coeff_one]
  split
  · subst_vars; simp
  · rw [map_zero]; exact (Real.exp_pos _).le

theorem variable_pay (x : X) : Pays v ρ (ρ x) (MvPowerSeries.X x) := by
  classical
  intro d
  rw [coeff_X]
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
  rw [coeff_mul]
  refine add_bound hv _ fun i hi => ?_
  have h := Finset.mem_antidiagonal.mp hi
  rw [map_mul,← h,cost_add,add_sub_add_comm,Real.exp_add]
  exact mul_le_mul (hf _) (hg _) (v.nonneg _) (Real.exp_pos _).le

theorem pow (hv : IsNonarchimedean v) (hf : Pays v ρ a f) (n : ℕ) :
    Pays v ρ (n*a) (f^n) := by
  induction n with
  | zero => simpa using (one (ρ:=ρ) (v:=v))
  | succ n ih => simpa [pow_succ,add_mul] using ih.mul hv hf

theorem rename [Finite X] (hv : IsNonarchimedean v) (hf : Pays v ρ a f)
    {j : X → Y} (hj : ∀ x, π (j x) = ρ x) : Pays v π a (MvPowerSeries.rename j f) := by
  intro d
  rw [coeff_rename]
  refine add_bound hv _ fun i hi => ?_
  rw [Set.Finite.mem_toFinset] at hi
  change i.mapDomain j = d at hi
  rw [← hi, cost_rename hj]
  exact hf i

theorem subst (hv : IsNonarchimedean v) (hf : Pays v ρ a f) (h : PowerSeries.HasSubst f)
    {s : PowerSeries K} (hs : ∀ n, v (PowerSeries.coeff n s) ≤ Real.exp (n*a)) :
    Pays v ρ 0 (PowerSeries.subst f s) := by
  intro d
  rw [PowerSeries.coeff_subst h, finsum_eq_sum _ (PowerSeries.coeff_subst_finite h s d)]
  refine add_bound hv _ fun i _ => ?_
  rw [smul_eq_mul,map_mul]
  refine (mul_le_mul (hs i) (hf.pow hv i d) (v.nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,add_sub_cancel,sub_zero]

end Pays
end OAI.NumberTheory.ExtendedRiemannHypothesis.Score
