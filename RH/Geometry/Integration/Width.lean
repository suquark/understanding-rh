module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Integration.Angle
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

lemma angularExcess_eval (v w : Plane) :
    Has (angularExcess v w) (‖v+w‖ + ‖v-w‖ - 2 * ‖v‖) :=
  ((unit_projection (v+w)).add (unit_projection (v-w))).sub ((unit_projection v).scale 2)

end OAI.NumberTheory.ExtendedRiemannHypothesis
