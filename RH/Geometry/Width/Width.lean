module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Width.Cell
public import RH.Geometry.Integration.Width

/-! # Width of cells

Express the Planar width as the angular integral of support.
It is thus intrinsic, independent of the finite generating set,
and inherits support's positivity, additivity, and homogeneity.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor ArcCost Filter
open scoped Real Classical RealInnerProductSpace

variable (K L : Cell)

lemma angular_eval : Has K.support K.width := by
  rw [width]
  convert Flat.Cap.planar K.vertices using 1
  funext P
  rw [support_eq,Flat.Cap.support,dite_eq_left K.vertices_nonempty]

lemma width_eq_angular : K.width = amount K.support := K.angular_eval.value.symm

/-- Planar width is independent of finite generating set. -/
lemma width_of_convexHull (s : Finset Plane) (h : convexHull ℝ (s : Set Plane) = K) :
    K.width = Flat.width s := by
  have hs : s.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), h]
    exact K.nonempty
  apply K.angular_eval.unique
  convert Flat.Cap.planar s using 1
  funext P
  rw [support_of_convexHull _ s hs h,Flat.Cap.support,dite_eq_left hs]

lemma width_hull (s : Finset Plane) : (hull s).width = Flat.width (insert 0 s) :=
  width_of_convexHull _ _ (by rw [coe_hull, Finset.coe_insert])

lemma width_hull_of_zero_mem {s : Finset Plane} (hs : 0 ∈ s) :
    (hull s).width = Flat.width s := by
  rw [width_hull, Finset.insert_eq_of_mem hs]

@[simp] lemma width_zero : width 0 = 0 := by
  apply (angular_eval _).unique
  rw [support_zero];exact Has.zero

lemma width_mono : Monotone width :=
  fun K L h => K.angular_eval.compare L.angular_eval (support_mono h)

@[simp] lemma width_add : (K + L).width = K.width + L.width := by
  apply (angular_eval _).unique
  rw [support_add]; exact K.angular_eval.add L.angular_eval

lemma width_sup_le : (K ⊔ L).width ≤ K.width + L.width := by
  rw [← width_add]
  exact width_mono (sup_le (le_add_of_nonneg_right L.zero_le) (le_add_of_nonneg_left K.zero_le))

@[simp] lemma width_seg (x : Plane) : (seg x).width = ‖x‖ := by
  apply (angular_eval _).unique
  convert unit_projection x using 1
  funext P;rw [support_seg]

lemma width_sup_sub :
    (K ⊔ L).width - K.width = amount (fun P => max (L.support P - K.support P) 0) := by
  symm
  apply Has.value
  convert (K ⊔ L).angular_eval.sub K.angular_eval using 1
  funext P
  rw [support_sup, PL.sup_apply, ← max_sub_sub_right, sub_self, max_comm]

/-- Width increment on adjoining a point; this integral appears in the low cost
`B_low` of equation (r:normalized). -/
lemma width_sup_seg_sub (x : Plane) :
    (K ⊔ seg x).width - K.width = amount (fun P => max (⟪x, P⟫ - K.support P) 0) := by
  rw [width_sup_sub]
  congr 1
  funext P
  rw [support_seg, ← max_sub_sub_right, max_assoc,
    max_eq_right (sub_nonpos.mpr (K.support_nonneg_apply _))]

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
