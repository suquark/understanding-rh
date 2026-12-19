module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Comparison.Aperture
public import RH.Geometry.Integration.Angle
import RH.Geometry.Integration.Width
import RH.Geometry.Width.Axis

/-!
# Bounds on the aperture mass

A symmetric tent over the aperture gives a rational lower bound from three widths.
-/

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open ArcCost

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

public lemma aperture_paid :
    Has (aperture.indicator (fun P : Plane => P 0)) apertureMass := apertureMass_circle

private lemma tent_cut (x y : ℝ) :
    max (|x| - |(-5)*x+2*y|) 0 ≤
      (if 0 < x ∧ 2*x ≤ y ∧ y ≤ 3*x then x else 0) +
      (if 0 < -x ∧ 2*(-x) ≤ -y ∧ -y ≤ 3*(-x) then -x else 0) := by
  rw [abs_eq_max_neg, abs_eq_max_neg]
  grind

public lemma apertureMass_lower : 1 / 100 ≤ apertureMass := by
  let v : Plane := !₂[-5,2]
  let f := aperture.indicator (fun P : Plane => P 0)
  have h : ‖v + axis‖ + ‖v - axis‖ - 2*‖v‖ ≤ apertureMass + apertureMass := by
    refine (angularExcess_eval v axis).compare (aperture_paid.add aperture_paid.antipode)
      (fun P => ?_)
    change angularExcess v axis P ≤ f P + f (-P)
    rw [angularExcess_eq, axis_inner, plane_inner]
    have t := tent_cut (P 0) (P 1)
    simp [v, f, aperture, Set.indicator] at t ⊢
    split_ifs at * <;> assumption
  have ha : ‖v+axis‖ ^ 2 = 20 := by rw [plane_norm_sq]; norm_num [v]
  have hb : ‖v-axis‖ ^ 2 = 40 := by rw [plane_norm_sq]; norm_num [v]
  have hv : ‖v‖ ^ 2 = 29 := by rw [plane_norm_sq]; norm_num [v]
  have ha' : 4.472 ≤ ‖v+axis‖ := by nlinarith only [ha, norm_nonneg (v+axis)]
  have hb' : 6.324 ≤ ‖v-axis‖ := by nlinarith only [hb, norm_nonneg (v-axis)]
  have hv' : ‖v‖ ≤ 5.386 := by nlinarith only [hv]
  linarith only [h, ha', hb', hv']

public lemma apertureMass_pos : 0 < apertureMass :=
  lt_of_lt_of_le (by norm_num) apertureMass_lower

/-- A convenient lower bound from restricting to the aperture. -/
public lemma mul_apertureMass_le (c : ℝ) {f : Plane → ℝ} {m : ℝ} (hf : Has f m)
    (hn : ∀ P, 0 ≤ f P) (h : ∀ P ∈ aperture, c * P 0 ≤ f P) :
    c * apertureMass ≤ m := by
  apply (aperture_paid.scale c).compare hf
  intro P
  by_cases e : P ∈ aperture
  · simpa only [Set.indicator_of_mem e] using h P e
  · simpa only [Set.indicator_of_notMem e,mul_zero] using hn P

public lemma apertureMass_le_one : apertureMass ≤ 1 := by
  have q : Has (fun P : Plane => max (P 0) 0) 1 := by
    simpa only [axis_inner,norm_axis] using unit_projection axis
  exact aperture_paid.compare q fun P => by
    by_cases e : P ∈ aperture
    · rw [Set.indicator_of_mem e];exact le_max_left ..
    · rw [Set.indicator_of_notMem e];exact le_max_right ..

end OAI.NumberTheory.ExtendedRiemannHypothesis
