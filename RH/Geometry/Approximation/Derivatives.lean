module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Geometry.Integration.Slope
public import RH.Geometry.Approximation.Potential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open Real
/-- Projected density. -/
@[expose] public def axis (t x : ℝ) : ℝ := 1 / (4 * t ^ 2 * sinh (x / (2 * t)) ^ 2)

/-- Mass above a projection threshold (positive). -/
@[expose] public def tail (t x : ℝ) : ℝ := (1 / (exp (x / t) - 1)) / t

variable {t x : ℝ}

/-- This bound controls both projection tails and price differences. -/
public theorem axis_le (ht : 0 < t) (hx : 0 < x) : axis t x ≤ 1/x^2 := by
  have h := SegmentEstimate.sinh_lower (show 0 ≤ x/(2*t) by positivity)
  have e := (div_le_iff₀ (by positivity : 0 < 2*t)).mp h
  exact one_div_le_one_div_of_le (by positivity)
    (by nlinarith only [pow_le_pow_left₀ hx.le e 2])

public theorem hasDerivAt_neg_tail (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -tail t x) (axis t x) x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hs : 0 < sinh (x / (2 * t)) := SegmentEstimate.sinh_pos (by positivity)
  convert! (((hasDerivAt_const x (1 : ℝ)).div
    (((hasDerivAt_id' x).div_const t).exp.sub_const 1) he.ne').div_const t).neg using 1
  unfold axis
  generalize u : sinh (x / (2*t)) = y at hs ⊢
  field_simp
  rw [← u]
  rw [sinh_eq, exp_neg, show exp (x / t) = exp (x / (2 * t)) ^ 2 by
    rw [← exp_nat_mul]; congr 1; ring]
  field_simp
  ring

public theorem hasDerivAt_neg_potential (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -potential t x) (tail t x) x := by
  have h : 0 < x / t := by positivity
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr h)
  have he' : 0 < 1 - exp (-(x / t)) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
  simp only [potential, neg_neg]
  convert! (((hasDerivAt_id' x).div_const t).neg.exp.const_sub 1).log he'.ne' using 1
  unfold tail
  dsimp
  field_simp
  rw [exp_neg]
  field_simp

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
