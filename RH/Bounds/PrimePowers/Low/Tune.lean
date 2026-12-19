module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Choosing the low sensor resolution

Two errors must be kept small: one from the finite resolution of the tents,
and one (entropy) per installed sensor. The latter decays exponentially in
the parameter used to pay archimedean expenses.

Set η = 1/(b B³) for B = b^d. Then each band requires at most
(log q) b² B⁶ / 3 plus its number of intervals in sensors.
A finite threshold on b and the elementary inequality 1+x ≤ exp x
suffice for the fee with archimedean parameter 3b.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

open Filter Real
open scoped Topology

/-- Sensor resolution parameter. -/
structure Resolution where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1 / 16

/-- Sufficient inequalities on `η` at scale `b`, given the common log-length
`L` of the bands and the polynomial bound `B`. The rate of mesh refinement has
to overcome even the number of signals in the cost analysis; but its spacing
should not be so small that the entropy costs per installed sensor would add
up to too much. -/
structure Resolution.Tuned (r : Resolution) (L B b : ℝ) : Prop where
  large : 2 ≤ b
  bound_pos : 0 < B
  cost_error : (L + B * (8 * r.η)) * (4 * r.η * B) + (B * (8 * r.η)) * B ≤ 1 / B
  entropy : 4 * (L / r.η ^ 2 + B) * (exp (-(3 * b)) * (2 * B)) ≤ 1 / B
  length : (L + B * (8 * r.η)) * 12 ≤ b

/-- A single bound on exp(3b) handles the entire mesh. -/
private lemma poly_exp (k : ℕ) (hk : 0 < k) {b : ℝ} (hb : (k:ℝ)^2 ≤ b) :
    b^k ≤ exp (3*b) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have hp := lt_of_lt_of_le (sq_pos_of_pos hk') hb
  have hq : b ≤ (b / (k:ℝ))^2 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hb hp.le).trans_eq (sq b).symm
  have hd : b / (k:ℝ) ≤ exp (b / k) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  calc
    _ ≤ ((exp (b/k))^2)^k := pow_le_pow_left₀ hp.le
      (hq.trans (pow_le_pow_left₀ (by positivity) hd _)) _
    _ = exp (2*b) := by
      rw [← exp_nat_mul, ← exp_nat_mul]
      congr 1
      push_cast
      field_simp
    _ ≤ _ := exp_le_exp.mpr (by linarith)

/-- Sufficient finite checks for arbitrary B. The resolution is reciprocal
polynomial, with no exponential mesh or asymptotic calibration. -/
lemma Resolution.calibrate {L B b : ℝ} (hb : 32 ≤ b) (hl : 24*L ≤ b)
    (hB : 1 ≤ B) (he : 16*b^3*B^8 ≤ exp (3*b)) :
    ∃ r : Resolution, r.η = 1/(b*B^3) ∧ r.Tuned L B b := by
  have bp : 0 < b := by linarith
  have Bp : 0 < B := by linarith
  let e := 1 / (b*B^3)
  have ep : 0 < e := by unfold e; positivity
  have es : e ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num)
      ((show 16 ≤ b by linarith).trans (le_mul_of_one_le_right bp.le (one_le_pow₀ hB)))
  have hd : B * (8*e) ≤ 1 := by
    unfold e
    field_simp
    nlinarith only [hb, le_mul_of_one_le_right bp.le (one_le_pow₀ (n:=2) hB)]
  have hlen : (L+B*(8*e))*12 ≤ b := by linarith
  refine ⟨⟨e,ep,es⟩, rfl, by linarith, Bp, ?_, ?_, hlen⟩
  · change (L+B*(8*e))*(4*e*B) + B*(8*e)*B ≤ _
    calc
      _ ≤ (b/12)*(4*e*B) + B*(8*e)*B := by
        gcongr
        linarith
      _ = (1 / (3*B) + 8 / b) / B := by
        unfold e
        field_simp
        ring
      _ ≤ 1/B := by
        apply div_le_div_of_nonneg_right _ Bp.le
        have h₁ : 1 / (3*B) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        have h₂ : 8/b ≤ 1/4 := (div_le_iff₀ bp).mpr (by linarith)
        linarith
  · change 4 * (L/e^2+B) * (exp (-(3*b)) * (2*B)) ≤ _
    have hb' : 1 ≤ b := by linarith
    have hs : B ≤ b^3*B^6 := by
      exact (le_self_pow₀ hB (by decide : (6:ℕ) ≠ 0)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb'))
    have hc : L/e^2+B ≤ 2*(b^3 * B^6) := by
      rw [two_mul]
      apply add_le_add _ hs
      calc
        _ ≤ b/e^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = _ := by unfold e; field_simp
    rw [exp_neg]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
        (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ (exp (3*b))⁻¹ * (2*B))).trans ?_
    field_simp
    rw [mul_comm b 3]
    linarith only [he]

/-- A concrete threshold for B = b^d. -/
lemma Resolution.at_mesh {L b : ℝ} (d : ℕ)
    (hb : 32 ≤ b) (hl : 24*L ≤ b) (hk : ((8*d+4:ℕ):ℝ)^2 ≤ b) :
    ∃ r : Resolution, r.η = 1/(b*(b^d)^3) ∧ r.Tuned L (b ^ d) b := by
  have hb' : 1 ≤ b := by linarith
  refine calibrate hb hl (one_le_pow₀ hb') ?_
  calc
    _ ≤ b*b^3*(b^d)^8 := by gcongr; linarith
    _ = b^(8*d+4) := by
      rw [← pow_mul, Nat.mul_comm d 8, pow_add]
      ring
    _ ≤ _ := poly_exp _ (by omega) hk

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
