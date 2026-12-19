module

public import RH.Tensor.Blocks.FusionSlope
public import RH.Tensor.Blocks.FusionWindow
public import RH.Tensor.Blocks.FusionExpChain

/-! The coefficient of the scaled local splitting series is a finite
integer calculation multiplied by a single, explicit scalar. -/
noncomputable section
namespace Fusion
open PowerSeries CyclotomicDigits

variable {K : Type} [Field K] [CharZero K] (p : ℕ) [hp : Fact p.Prime]

private def base (K : Type) [Field K] (p : ℕ) : PowerSeries K :=
  X + (p:K)⁻¹ • X^p

omit [CharZero K] in
private lemma base_zero : constantCoeff (base K p) = 0 := by
  simp [base, smul_eq_C_mul, hp.out.ne_zero]

private lemma base_derivative : derivative (base K p) = 1 + (X : PowerSeries K)^(p-1) := by
  have hpK : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [base, map_add, derivative_X, Derivation.map_smul, derivative_pow, derivative_X, mul_one,
    smul_eq_C_mul, ← mul_assoc, ← map_natCast C, ← map_mul, inv_mul_cancel₀ hpK, map_one, one_mul]

private lemma iterate_id (n : ℕ) :
    derivative^[n] (subst (base K p) (exp K)) =
     (((nabla p (1:K) 1)^[n] 1 : Polynomial K) : PowerSeries K) *
      subst (base K p) (exp K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      derivative_exp_subst _ (base_zero p), base_derivative, derivative_coe,
      Function.iterate_succ_apply', nabla]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X, map_one]
    ring

private lemma factorial_coeff (n : ℕ) :
    (n.factorial:K) * coeff n (subst (base K p) (exp K)) = ((Window.value p (1:ℤ) 1 n : ℤ) : K) := by
  rw [← constantCoeff_iterate_derivative, iterate_id, map_mul,
    constant_exp_subst _ (base_zero p), mul_one, Polynomial.constantCoeff_coe]
  have h := Window.map_value p (1:ℤ) 1 (Int.castRingHom K) hp.out.pos n
  rw [map_one, Window.correct (R:=K) p 1 1 hp.out.pos] at h
  exact h.symm

/-- Valid for every scale, before fixing the arithmetic absolute value. -/
public theorem scaled_coefficient (a : K) (n : ℕ) :
    coeff n (subst (a • (X : PowerSeries K) + ((p:K)⁻¹ * a^p) • X^p) (exp K)) =
      ((Window.value p (1:ℤ) 1 n : ℤ) : K) * a^n / (n.factorial:K) := by
  have h : rescale a (subst (base K p) (exp K)) =
      subst (a • (X : PowerSeries K) + ((p:K)⁻¹ * a^p) • X^p) (exp K) := by
    have hs : HasSubst (a • (X : PowerSeries K)) := .smul_X' _
    rw [rescale_eq_subst, subst_comp_subst_apply (.of_constantCoeff_zero' (base_zero p)) hs,
      base, subst_add hs, subst_smul hs, subst_pow hs, subst_X hs, smul_pow, mul_smul]
  rw [← h, coeff_rescale, eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero),
    ← factorial_coeff p]
  ring

end Fusion
