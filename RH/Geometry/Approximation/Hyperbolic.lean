module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Geometry.Integration.Slope
public import RH.Geometry.Approximation.Derivatives

public import RH.Geometry.Approximation.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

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

/-- Halving the argument increases the normalized radial density.
At every scale it is bounded above by the corresponding cosh. -/
public theorem mul_cosh_le (hx : 0 < x) : x ^ 3 * cosh x ≤ sinh x ^ 3 := by
  let f (y : ℝ) := y^3 * cosh y / sinh y^3
  have half (y : ℝ) (hy : 0 < y) : f (2*y) ≤ f y := by
    have hs := SegmentEstimate.sinh_pos hy
    have hc := cosh_pos y
    have e : cosh (2*y) ≤ cosh y ^ 4 := by
      rw [two_mul,cosh_add]
      nlinarith only [sq_nonneg (cosh y ^ 2 - 1),cosh_sq_sub_sinh_sq y]
    unfold f
    rw [show sinh (2*y) = 2*sinh y*cosh y by rw [two_mul,sinh_add];ring]
    field_simp
    exact e
  have bound (n : ℕ) : f x ≤ f (x/2^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have eq : 2*(x/2^(n+1)) = x/2^n := by rw [pow_succ];field_simp
      have e := half (x/2^(n+1)) (by positivity)
      rw [eq] at e
      exact ih.trans e
  have lim : Tendsto (fun n : ℕ => x/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  apply (div_le_one (pow_pos (SegmentEstimate.sinh_pos hx) 3)).mp
  change f x ≤ 1
  rw [← cosh_zero]
  apply ge_of_tendsto (continuous_cosh.continuousAt.tendsto.comp lim)
  apply Eventually.of_forall
  intro n
  refine (bound n).trans ?_
  let y := x/2^n
  have hy : 0 < y := by unfold y; positivity
  change f y ≤ cosh y
  unfold f
  rw [div_le_iff₀ (pow_pos (SegmentEstimate.sinh_pos hy) _),mul_comm (cosh y)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hy.le (SegmentEstimate.sinh_lower hy.le) _) (cosh_pos y).le


public theorem kernel_le (ht : 0 < t) (hx : 0 < x) :
    kernel t x ≤ 1 / (π * x ^ 4) := by
  have hy : 0 < x / (2 * t) := by positivity
  have hs : 0 < sinh (x / (2 * t)) := SegmentEstimate.sinh_pos hy
  have h := mul_cosh_le hy
  unfold kernel
  field_simp [hs.ne'] at h ⊢
  linear_combination h

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
