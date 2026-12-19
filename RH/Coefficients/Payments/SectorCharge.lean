module
public import RH.Coefficients.Payments.SectorScalar
import all RH.Coefficients.Phase.Charge
public import RH.Coefficients.Score.RawTerminal

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open Score
variable {R K : Type} [CommRing R] [Field K] {p : ℕ}

/-- Displayed payment for the denominator p. -/
noncomputable def amount (D : LocalData R K p) := D.c * Real.log p

/-- Displayed payment for one factorial index. -/
noncomputable def allowance (D : LocalData R K p) := D.amount / (p-1:ℝ)

/-- What remains after charging the n factors. May be negative. -/
noncomputable def owe (D : LocalData R K p) (n : ℕ) :=
  D.allowance - n * D.beta

@[simp] theorem owe_zero (D : LocalData R K p) : D.owe 0 = D.allowance := by simp [owe]

theorem amount_add [Fact p.Prime] (D : LocalData R K p) :
    D.amount + D.allowance = p * D.allowance := by
  have h : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have := sub_pos.mpr h
  unfold allowance
  field_simp
  ring

namespace Scalar
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [hp : Fact p.Prime]
variable {D : LocalData R K p} {P H : AbsoluteValue K ℝ} {t : ℝ}

theorem limits (h : D.Scalar t P H) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a * (D.c + p * D.beta) ≤ D.edge t ∧
        ∀ x, Real.log (H x) = a * Real.log (P x) :=
  ⟨_,(D.fits h.pos).1,(D.fits h.pos).2.1,(D.fits h.pos).2.2,h.scaled⟩

lemma lt_one (h : D.Scalar t P H) : P p < 1 := by
  by_contra! he
  refine not_lt.mpr (Real.log_nonneg he) ?_
  rw [h.hot]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos D.pos (Real.log_pos (by exact_mod_cast hp.out.one_lt)))) h.pos

omit [Fact p.Prime] in
lemma hot_unit (h : D.Scalar t P H) : Score.unit P p = D.amount/t := by
  rw [Score.unit,h.hot,amount,neg_div,neg_neg]

omit [Fact p.Prime] in
lemma hot_allow (h : D.Scalar t P H) : Score.radius P p = D.allowance/t := by
  rw [Score.radius,h.hot_unit,allowance,div_right_comm]

omit [Fact p.Prime] in
lemma hot_owe (h : D.Scalar t P H) (n : ℕ) : Score.weight P p n = D.owe n/t := by
  rw [Score.weight,h.hot_allow,Score.gain,h.hot_unit,owe,beta,amount]
  ring

lemma coeff_price [CharZero K] (h : D.Scalar t P H) (j : ℕ) :
    Real.log (P (D.coeff j)) =
      j * D.allowance / t - defect p j * (D.amount / t) := by
  rw [coeff,one_div,log_factorial h.ultra h.lt_one,h.hot_allow,h.hot_unit,mul_div_assoc]

lemma coeff_max [CharZero K] (h : D.Scalar t P H) (j : ℕ) :
    Real.log (P (D.coeff j)) ≤ j * D.allowance / t := by
  rw [h.coeff_price,← h.hot_unit]
  exact sub_le_self _ (mul_nonneg (defect_nonneg j) (unit_nonneg h.lt_one))

lemma reduced_coeff [CharZero K] (h : D.Scalar t P H) (j : ℕ) :
    Real.log (H (D.coeff j)) ≤ j * (D.fraction t * D.allowance) / t := by
  rw [h.scaled]
  exact (mul_le_mul_of_nonneg_left (h.coeff_max j) (D.fits h.pos).1.le).trans_eq (by ring)

lemma reduced_range [CharZero K] (h : D.Scalar t P H) {n : ℕ} (hn : n ≤ p) (j : ℕ) :
    let U := Real.log (H (D.coeff j)) - j * (D.fraction t * D.owe n) / t
    (-(j * D.edge t / t) ≤ U ∧ U ≤ j * D.edge t / t) := by
  let a := D.fraction t
  obtain ⟨ha,_,le⟩ := D.fits h.pos
  have hc : a * D.c ≤ D.edge t :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg p) D.beta_pos.le)) ha.le).trans le
  have hs : a * (n * D.beta) ≤ D.edge t :=
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hn) D.beta_pos.le).trans (le_add_of_nonneg_left D.pos.le)) ha.le).trans le
  dsimp only
  constructor
  · have aux : defect p j * Real.log p ≤ j := by
      refine (defect_log (p:=p) j).trans ?_
      simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < (j:ℝ)+1)
    rw [h.scaled,h.coeff_price,owe,amount]
    have bound := div_le_div_of_nonneg_right
      (mul_le_mul aux hc (mul_nonneg ha.le D.pos.le) (Nat.cast_nonneg j)) h.pos.le
    have positive := div_nonneg
      (mul_nonneg (Nat.cast_nonneg j) (mul_nonneg ha.le
      (mul_nonneg (Nat.cast_nonneg n) D.beta_pos.le))) h.pos.le
    dsimp only [a] at bound
    linear_combination bound + positive
  · have bound := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg j)) h.pos.le
    dsimp only [a] at bound
    rw [owe]
    linear_combination (h.reduced_coeff j) + bound

theorem log_coeff_unit [CharZero K]
    (h : D.Scalar t P H) (j : ℕ) :
    j * D.allowance / t - Real.log (P (D.coeff j)) ≤ (D.unitCost t / 2 * j)/t + D.unitCost t := by
  let s := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.mpr h.pos
  have h₄ := mul_le_mul_of_nonneg_left
    ((defect_log (p:=p) j).trans (split_log j hs)) D.pos.le
  rw [h.coeff_price,sub_sub_cancel,amount,← mul_div_assoc,
    mul_left_comm (defect p j) D.c]
  refine (div_le_div_of_nonneg_right h₄ h.pos.le).trans_eq ?_
  change _ = (D.c/s/2*j)/t+D.c/s
  rw [mul_add,add_div]
  congr 1
  · ring
  · exact (div_eq_div_iff h.pos.ne' hs.ne').mpr (by rw [mul_assoc,show s*s=t from Real.mul_self_sqrt h.pos.le])

end Scalar
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
