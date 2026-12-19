module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Integration.Angle
public import Mathlib.Analysis.Convex.Radon
public import RH.Tensor.Layout.Geometry

public section
open ArcCost OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- The amount by which the transverse form exceeds the main form.
The three positive parts allow an exact evaluation by pair widths. -/
noncomputable def angularExcess (v w P : Plane) : ℝ :=
  max ⟪v+w,P⟫ 0 + max ⟪v-w,P⟫ 0 - 2 * max ⟪v,P⟫ 0

lemma angularExcess_eq (v w P : Plane) :
    angularExcess v w P = max (|⟪w,P⟫| - |⟪v,P⟫|) 0 := by
  rw [angularExcess, inner_add_left, inner_sub_left, abs_eq_max_neg, abs_eq_max_neg]
  grind

lemma angularExcess_nonneg (v w P : Plane) : 0 ≤ angularExcess v w P := by
  rw [angularExcess_eq]
  exact le_max_right _ _

lemma angularExcess_lower (v w P : Plane) :
    ⟪w,P⟫ - |⟪v,P⟫| ≤ angularExcess v w P := by
  rw [angularExcess_eq]
  exact (sub_le_sub (le_abs_self _) le_rfl).trans (le_max_left _ _)

lemma angularExcess_eval (v w : Plane) :
    Has (angularExcess v w) (‖v+w‖ + ‖v-w‖ - 2 * ‖v‖) :=
  ((unit_projection (v+w)).add (unit_projection (v-w))).sub ((unit_projection v).scale 2)

lemma integral_angularExcess (v w : Plane) :
    amount (angularExcess v w) = ‖v+w‖ + ‖v-w‖ - 2 * ‖v‖ := (angularExcess_eval ..).value

lemma angularExcess_circle (v w : Plane) :
    circle (fun θ => angularExcess v w (point 1 θ)) (amount (angularExcess v w)) := by
  rw [integral_angularExcess]
  exact angularExcess_eval .. 

lemma integral_angularExcess_le (v w : Plane) {a : ℝ} (ha : 0 < a) (hv : a ≤ ‖v‖) :
    amount (angularExcess v w) ≤ ‖w‖^2 / a := by
  rw [integral_angularExcess]
  refine le_trans (b := ‖w‖^2 / ‖v‖) ?_ (div_le_div_of_nonneg_left (sq_nonneg _) ha hv)
  rw [le_div_iff₀ (ha.trans_le hv)]
  nlinarith only [parallelogram_law_with_norm ℝ v w,
    sq_nonneg (‖v+w‖ - ‖v‖), sq_nonneg (‖v-w‖ - ‖v‖)]

end OAI.NumberTheory.ExtendedRiemannHypothesis
