module
public import RH.Coefficients.Score.Weighted
public import RH.Coefficients.Phase.Exp

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open PowerSeries
variable {R K L X Y : Type} [CommRing R] [Field K] {p : ℕ}
    (D : LocalData R K p) {P H : AbsoluteValue K ℝ} {t : ℝ}

/-- For the Frobenius correction the multiplier is the p-th power. -/
def balance (n : ℕ) (q : Bool) : ℝ := if q then D.owe n + D.amount else D.owe n
@[simp] theorem balance_false (n : ℕ) : D.balance n false = D.owe n := rfl
@[simp] theorem balance_true (n : ℕ) : D.balance n true = D.owe n + D.amount := rfl

theorem balance_frob [Fact p.Prime] : D.balance p true = p * D.owe 1 := by
  rw [balance_true,owe,owe]
  linear_combination D.amount_add

variable [CharZero K] (q : Bool)

theorem basis_coeff (i : ℕ) : PowerSeries.coeff i (D.basis true) = (p:K)⁻¹ ^ i / (i.factorial:K) := by
  simp [basis,PowerSeries.coeff_rescale,PowerSeries.coeff_exp,div_eq_mul_inv,mul_comm]

variable {D} [Fact p.Prime]

lemma Scalar.rate (h : D.Scalar t P H) (n : ℕ) (j : ℕ) :
    Real.log (P (PowerSeries.coeff j (D.basis q))) ≤ j * (n * D.beta + D.balance n q) / t := by
  cases q
  · have eq : (n:ℝ) * D.beta + D.balance n false = D.allowance := by
      simp [owe]
    rw [eq]
    rw [D.coeff_exp]
    exact h.coeff_max _
  have eq : (n:ℝ) * D.beta + D.balance n true = p * D.allowance := by
    rw [balance_true,owe,← D.amount_add]; ring
  rw [eq,D.basis_coeff]
  have hh := Score.correction h.ultra h.lt_one j
  rw [h.hot_allow] at hh
  have pos : 0 < P ((p:K)⁻¹ ^ j / (j.factorial:K)) :=
    P.pos (div_ne_zero (pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr
     (Fact.out : p.Prime).ne_zero))) (Nat.cast_ne_zero.mpr j.factorial_ne_zero))
  exact ((Real.log_le_iff_le_exp pos).mpr hh).trans_eq (by ring)

lemma Scalar.rate_scaled (h : D.Scalar t P H) (n : ℕ) (j : ℕ) :
    Real.log (H (PowerSeries.coeff j (D.basis q))) ≤
    j * (n * D.beta + D.fraction t * D.balance n q) / t := by
  let θ := D.fraction t
  obtain ⟨hθ,h1,_⟩ := D.fits h.pos
  rw [h.scaled]
  refine (mul_le_mul_of_nonneg_left (h.rate q n j) hθ.le).trans ?_
  have ok := div_nonneg (mul_nonneg (Nat.cast_nonneg j)
    (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (sub_nonneg.mpr h1) D.beta_pos.le))) h.pos.le
  linear_combination ok

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
