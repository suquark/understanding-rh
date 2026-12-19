module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Geometry.Integration.Slope
public import RH.Geometry.Approximation.Cut
public import RH.Geometry.Approximation.Derivatives
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # A second difference of one-wire prices -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace BoseMeasure.Second
open Real Set

variable {t : ℝ}

lemma difference (ht : 0 < t) {b r : ℝ} (hr : 0 < r) (hb : 2*r ≤ b) :
    potential t (b-r) + potential t (b+r) - 2 * potential t b ≤ 4*r^2/b^2 := by
  have bp : 0 < b := by linarith
  let f (x : ℝ) := -potential t x - -potential t (x+r)
  let g (x : ℝ) := tail t x - tail t (x+r)
  have hd (x : ℝ) (hx : b-r ≤ x) : HasDerivAt f (g x) x := by
    have hx' : 0 < x := by linarith
    have e := (hasDerivAt_neg_potential ht (add_pos hx' hr)).comp x
      ((hasDerivAt_id' x).add_const r)
    rw [mul_one] at e
    exact (hasDerivAt_neg_potential ht hx').sub e
  have step (x : ℝ) (hx : b-r ≤ x) : g x ≤ 4 / b^2 * r := by
    have high (z : ℝ) (hz : x ≤ z) : b/2 ≤ z := by linarith
    have l := SegmentEstimate.upper (show x ≤ x+r by linarith)
      (f:=fun z => -tail t z) (g:=axis t) (k:=4 / b^2)
      (fun z hz => hasDerivAt_neg_tail ht (by linarith [high z hz.1]))
      (fun z hz => by
        have d := high z hz.1
        have pos : 0 < z := by linarith
        refine (axis_le ht pos).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [pow_le_pow_left₀ (show 0 ≤ b/2 by positivity) d 2])
    rw [add_sub_cancel_left, neg_sub_neg] at l
    exact l
  have h := SegmentEstimate.upper (show b-r ≤ b by linarith) (f:=f) (g:=g)
    (k:=4 / b^2 * r) (fun x hx => hd x hx.1) (fun x hx => step x hx.1)
  unfold f at h
  rw [sub_add_cancel,sub_sub_cancel, mul_assoc, ← sq, div_mul_eq_mul_div] at h
  linarith only [h]
end BoseMeasure.Second
end OAI.NumberTheory.ExtendedRiemannHypothesis
