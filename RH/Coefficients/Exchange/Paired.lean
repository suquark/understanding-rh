module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Coefficients.Phase.Charge

public import RH.Coefficients.Exchange.Defs
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
import RH.Coefficients.Bose.Universal
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Sectors.Law
import RH.Coefficients.Masks.ProofModel
import RH.Coefficients.Exchange.Pressure
import RH.Coefficients.Phase.Phase

/-!
# Cancellation of paired rows

A single row u carries taps at J and dual B. Exchanging
the latter against row v gives the phase of -uv. The auxiliary
price is computed by the scalar formula before subtraction.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open Bose

variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}

-- The exchange happens on top of row u, with signal -u.

open Real
private lemma log_loss {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    log (1/(1-Real.exp (-x))) ≤ log (1/(1-Real.exp (-(x+y)))) + y/x := by
  have px : 0 < 1 - Real.exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have pxy : 0 < 1 - Real.exp (-(x+y)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by linarith)))
  have h1 : Real.exp (-x) * x ≤ 1-Real.exp (-x) := by
    rw [exp_neg]
    field_simp
    linarith only [add_one_le_exp x]
  have h2 : 1 - Real.exp (-(x+y)) ≤ 1 - Real.exp (-x) + Real.exp (-x) * y := by
    rw [neg_add,exp_add]
    nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-y)) (exp_pos (-x)).le]
  have h3 : (1-Real.exp (-(x+y))) / (1-Real.exp (-x)) - 1 ≤ y/x := by
    rw [sub_le_iff_le_add,div_le_iff₀ px]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h1 hy,mul_le_mul_of_nonneg_right h2 hx.le]
  rw [one_div,one_div,log_inv,log_inv]
  have h4 := (log_le_sub_one_of_pos (div_pos pxy px)).trans h3
  rw [log_div pxy.ne' px.ne'] at h4
  linarith only [h4]

private lemma wire_loss {t r c h : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hc : 0 < c) (hh : 0 < h) :
    r * log (1 / (1 - Real.exp (-c / t / r))) ≤
      r * log (1 / (1 - Real.exp (-(c + h) / t / r))) + r*h/c := by
  rcases hr.eq_or_lt with he | hr
  · rw [← he]; simp
  have e : h/t/r / (c/t/r) = h/c := by field_simp
  have H := log_loss (show 0 < c/t/r by positivity) (show 0 ≤ h/t/r by positivity)
  rw [e,← add_div,← add_div] at H
  simp only [neg_div,mul_div_assoc]
  simpa only [mul_add] using mul_le_mul_of_nonneg_left H hr.le

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
