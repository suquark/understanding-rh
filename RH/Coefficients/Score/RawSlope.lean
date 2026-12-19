module
public import RH.Coefficients.Score.RawValuation
public import RH.Tensor.Blocks.FusionCoefficient
public import RH.Tensor.Blocks.FusionNormalize
public import RH.Coefficients.Phase.Exp

/-!
A valuation budget for exp(X + X^p / p) over the original coefficient field.
All log costs below use the absolute value supplied on that field.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score
open PowerSeries Real
variable {K : Type} [Field K] [CharZero K] {p : ℕ} [hp : Fact p.Prime]
variable {v : AbsoluteValue K ℝ}

/-- Log norm of a denominator p. -/
def unit (v : AbsoluteValue K ℝ) (p : ℕ) : ℝ := -log (v p)

/-- Log allowance per factorial index. -/
def radius (v : AbsoluteValue K ℝ) (p : ℕ) : ℝ := unit v p / (p - 1 : ℝ)

/-- Deduction per factor. -/
def gain (v : AbsoluteValue K ℝ) (p : ℕ) : ℝ :=
  unit v p * ((p - 1 : ℝ) / (p : ℝ)^2)

def weight (v : AbsoluteValue K ℝ) (p n : ℕ) : ℝ := radius v p - n * gain v p

omit [CharZero K] hp in
lemma unit_nonneg (hv' : v p < 1) : 0 ≤ unit v p :=
  neg_nonneg.mpr (Real.log_nonpos (v.nonneg _) hv'.le)

omit [CharZero K] in
lemma log_factorial (hv : IsNonarchimedean v) (hv' : v p < 1) (n : ℕ) :
    log (v (n.factorial : K)⁻¹) = n * radius v p - defect p n * unit v p := by
  rw [map_inv₀, Real.log_inv, av_natCast hv hv' n.factorial_ne_zero, Real.log_pow]
  unfold radius defect unit
  ring

lemma factorial (hv : IsNonarchimedean v) (hv' : v p < 1) (n : ℕ) :
    v (n.factorial : K)⁻¹ ≤ Real.exp (n * radius v p) := by
  rw [← Real.log_le_iff_le_exp (v.pos (inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero))),
    log_factorial hv hv']
  exact sub_le_self _ (mul_nonneg (defect_nonneg n) (unit_nonneg hv'))

lemma correction (hv : IsNonarchimedean v) (hv' : v p < 1) (n : ℕ) :
    v ((p:K)⁻¹ ^ n / (n.factorial:K)) ≤ Real.exp (n * (p * radius v p)) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h0 := sub_pos.mpr h
  have hp0 : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [div_eq_mul_inv, map_mul, map_pow, map_inv₀]
  have eq : (p:ℝ) * radius v p = unit v p + radius v p := by
    unfold radius
    field_simp
    ring
  rw [eq,mul_add,Real.exp_add,Real.exp_nat_mul]
  have one : Real.exp (unit v p) = (v p)⁻¹ := by
    rw [unit, Real.exp_neg, Real.exp_log (v.pos hp0)]
  rw [one]
  exact mul_le_mul_of_nonneg_left (factorial hv hv' _) (by have := v.nonneg p; positivity)

omit [CharZero K] in
lemma gain_bounded (hv' : v p < 1) {a : ℕ} (h : a ≤ p) :
    a * gain v p ≤ unit v p := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have ha : (a:ℝ) ≤ p := by exact_mod_cast h
  have : (a:ℝ) * (((p:ℝ)-1)/(p:ℝ)^2) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (p:ℝ)^2)]
    nlinarith [(mul_le_mul_of_nonneg_right ha hp0.le),Nat.cast_nonneg (α:=ℝ) a]
  rw [gain,mul_left_comm]
  exact mul_le_of_le_one_right (unit_nonneg hv') this

omit [CharZero K] in
private lemma slope_bound (hv' : v p < 1) (n : ℕ) :
    ((padicValNat p n.factorial : ℝ) - ((n/p - n/p^2 : ℕ) : ℝ)) * unit v p ≤
       n * weight v p 1 := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0:ℝ) < p := zero_lt_one.trans h
  have h1 := sub_pos.mpr h
  have h2 :
      ((p:ℝ)-1)^2 * n + (p:ℝ)^2*((p-1:ℝ)*padicValNat p n.factorial) ≤
      (p:ℝ)^2 * ((n:ℝ)+(p-1:ℝ)*((n/p-n/p^2 : ℕ):ℝ)) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le]
    exact_mod_cast FiniteBlocks.slope p n
  have h3 : (padicValNat p n.factorial : ℝ) - ((n/p-n/p^2 : ℕ):ℝ)
      ≤ (n : ℝ) * (1/((p:ℝ)-1) - ((p:ℝ)-1)/(p:ℝ)^2) := by
    field_simp
    linarith only [h2]
  refine (mul_le_mul_of_nonneg_right h3 (unit_nonneg hv')).trans_eq ?_
  unfold weight radius gain
  push_cast
  ring

/-- The integer coefficient from the finite block recursion, with no roots in K. -/
lemma dwork (hv : IsNonarchimedean v) (hv' : v p < 1) (n : ℕ) :
    v (coeff n (subst ((X:PowerSeries K) + (p:K)⁻¹ • X^p) (PowerSeries.exp K)))
        ≤ Real.exp (n * weight v p 1) := by
  have ht := Fusion.scaled_coefficient p (1:K) n
  rw [one_smul,one_pow,mul_one,one_pow,mul_one] at ht
  rw [ht]
  let e := n/p-n/p^2
  have hd : (p:ℤ)^e ∣ Fusion.Window.value p 1 1 n :=
    ⟨Fusion.Scaled.quotient p 1 1 n,Fusion.Scaled.exact_factor p 1 1 (by simp) n⟩
  obtain ⟨b, hb⟩ := hd
  rw [hb,Int.cast_mul,Int.cast_pow,Int.cast_natCast,map_div₀,map_mul,map_pow,
    av_natCast hv hv' n.factorial_ne_zero]
  have hil : v b ≤ 1 := hv.apply_intCast_le_one (by simp) (map_one v) v.map_neg
  have hvp := v.pos (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  refine (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (pow_nonneg hvp.le e) hil) (pow_nonneg hvp.le _)).trans ?_
  rw [← Real.log_le_iff_le_exp (div_pos (pow_pos hvp _) (pow_pos hvp _)),
    Real.log_div (pow_ne_zero _ hvp.ne') (pow_ne_zero _ hvp.ne'),Real.log_pow,Real.log_pow]
  have h := slope_bound hv' n
  unfold unit at h
  dsimp [e]
  linarith only [h]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score
