module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Geometry.Integration.Slope
public import RH.Geometry.Approximation.Derivatives

public import RH.Geometry.Approximation.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
## Scalar calculations for Bose density
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

open Real Filter Set
open scoped Topology

variable {t x : ℝ}

public theorem kernel_nonneg (ht : 0 < t) (hx : 0 ≤ x) : 0 ≤ kernel t x := by
  unfold kernel
  have hh : 0 ≤ x / (2*t) := by positivity
  have v := hh.trans (SegmentEstimate.sinh_lower hh)
  exact div_nonneg (cosh_pos _).le
    (mul_nonneg (by positivity) (pow_nonneg v _))

public theorem hasDerivAt_neg_axis (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -axis t x) (2 * π * x * kernel t x) x := by
  have hs : 0 < sinh (x / (2 * t)) := SegmentEstimate.sinh_pos (by positivity)
  convert! ((hasDerivAt_const x (1 : ℝ)).div
    (((((hasDerivAt_id' x).div_const (2 * t)).sinh).fun_pow 2).const_mul (4 * t ^ 2))
    (mul_pos (by positivity) (pow_pos hs _)).ne').neg using 1
  unfold kernel
  -- Make the denominator a variable so positivity uses the bound just proved.
  generalize h : sinh (x / (2 * t)) = y at hs ⊢
  field_simp [hs.ne']
  ring

/-- Hyperbolic Lazarević inequality in the form needed for the sharp bound. -/
private theorem mul_cosh_le (hx : 0 ≤ x) : x ^ 3 * cosh x ≤ sinh x ^ 3 := by
  let r (x : ℝ) := cosh x ^ (1 / 3 : ℝ)
  have rc (x) : r x ^ 3 = cosh x := by
    unfold r
    rw [← rpow_mul_natCast (cosh_pos x).le]; norm_num
  have rp (x) : 0 < r x := rpow_pos_of_pos (cosh_pos x) _
  have rd (x) : HasDerivAt r (sinh x * (1 / 3) * (r x / cosh x)) x := by
    convert! (hasDerivAt_cosh x).rpow_const (p := 1 / 3) (.inl (cosh_pos x).ne') using 1
    rw [rpow_sub_one (cosh_pos x).ne']
  have d (x) : HasDerivAt (fun x => sinh x / r x - x)
      ((r x ^ 2 - 1) ^ 2 * (2 * r x ^ 2 + 1) / (3 * cosh x * r x)) x := by
    convert! ((hasDerivAt_sinh x).div (rd x) (rp x).ne').sub (hasDerivAt_id' x) using 1
    rw [← rc]
    have := rp x
    field_simp
    have h := cosh_sq_sub_sinh_sq x
    rw [← rc] at h
    linear_combination -h
  have h := SegmentEstimate.rise hx
    (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => d x)
    (fun x _ => by have := rp x; positivity)
  simp only [sinh_zero, zero_div, sub_zero, sub_nonneg] at h
  rw [← rc, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hx (rp x).le) ((le_div_iff₀ (rp x)).mp h) _

public theorem kernel_le (ht : 0 < t) (hx : 0 < x) :
    kernel t x ≤ 1 / (π * x ^ 4) := by
  have hy : 0 < x / (2 * t) := by positivity
  have hs : 0 < sinh (x / (2 * t)) := SegmentEstimate.sinh_pos hy
  have h := mul_cosh_le hy.le
  unfold kernel
  field_simp [hs.ne'] at h ⊢
  linear_combination h

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
