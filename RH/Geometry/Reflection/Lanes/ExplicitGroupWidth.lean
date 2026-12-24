import RH.Geometry.Reflection.Lanes.ExplicitBase
import RH.Tensor.Layout.Geometry
import RH.Geometry.Width.Axis
import RH.Prices.Rules.Scale

/-! The extra lower point does not change the increase in width on
adjoining the top point. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Flat Flat.Cap
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror
open UniformDigits.BinaryInitial
open scoped RealInnerProductSpace Classical
namespace BinaryExplicit

variable {E : ℝ}

private lemma opposite (E : ℝ) : left E = -right E := by
  ext i
  fin_cases i <;> simp [left, right]

private lemma radius (he : 0 < E) : ‖right E‖ = 3*E := by
  rw [← Real.sqrt_sq (norm_nonneg _), plane_norm_sq]
  simp [right, Real.sqrt_sq (show (0:ℝ) ≤ 3*E by positivity)]

private lemma axis_support (E : ℝ) : support (axis E) = support {-right E, right E} := by
  funext g
  rw [axis,opposite,ins (Finset.insert_nonempty ..),
    ins (Finset.singleton_nonempty _),support_one,inner_zero_left,inner_neg_left]
  exact max_eq_right (by grind)

theorem axis_width (he : 0 < E) : Flat.width (axis E) = 6*E := by
  rw [Flat.width,axis_support,← Flat.width,width_pair, dist_eq_norm, ← neg_add',
    norm_neg,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num),radius he]
  ring

theorem controller_extra (he : 0 < E) :
    Flat.width (insert (E • tip) (controller E)) - Flat.width (controller E) =
      Flat.width (insert (E • tip) (axis E)) - Flat.width (axis E) := by
  let p := (-4*E) • tip
  have sites : controller E = insert p (axis E) := by
    have e : p = !₂[0,-4*E] := by ext i; fin_cases i <;> simp [p,tip]
    ext g
    simp only [controller,axis,left,right,e,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [sites]
  have hs : (axis E).Nonempty := ⟨0,by simp [axis]⟩
  refine ((planar _).sub (planar _)).unique ?_
  have same : (fun g => support (insert (E • tip) (insert p (axis E))) g -
        support (insert p (axis E)) g) =
      (fun g => support (insert (E • tip) (axis E)) g - support (axis E) g) := by
    funext g
    have h : 0 ≤ support (axis E) g := by
      simpa only [inner_zero_left] using le_support (show (0:Plane) ∈ axis E by simp [axis]) g
    simp only [ins (Finset.insert_nonempty ..),ins hs,p,real_inner_smul_left]
    rcases le_total ⟪tip,g⟫ 0 with neg | pos
    · have upper := mul_nonpos_of_nonneg_of_nonpos he.le neg
      rw [max_eq_right (upper.trans (h.trans (le_max_right ..))),max_eq_right (upper.trans h)]
      simp
    · rw [max_eq_right ((mul_nonpos_of_nonpos_of_nonneg (by linarith : -4*E ≤ 0) pos).trans h)]
  rw [same]
  exact (planar _).sub (planar _)

theorem above_controller (he : 0 < E) : E • tip ∉ controller E := by
  intro h
  have k := (controlled he).lower _ h
  simp at k
  linarith

end BinaryExplicit

namespace LocalMirror.IceLane
lemma tip_width {S : Finset Plane} {E : ℝ} (he : 0 < E) (origin : 0 ∈ S) :
    Flat.width S ≤ Flat.width (insert (E • tip) S) ∧ Flat.width (insert (E • tip) S) ≤ Flat.width S + E := by
  constructor
  · apply (Flat.Cap.planar _).compare (Flat.Cap.planar _)
    intro g
    rw [Flat.Cap.ins ⟨0,origin⟩]
    exact le_max_right ..
  have eq : Flat.width {E • tip,0} = E := by
    rw [Flat.Cap.width_pair,dist_zero_right,norm_smul,Real.norm_of_nonneg he.le,norm_tip,mul_one]
  apply le_trans _ (le_of_eq (congrArg (Flat.width S + ·) eq))
  apply (Flat.Cap.planar _).compare ((Flat.Cap.planar S).add (Flat.Cap.planar {E • tip,0}))
  intro g
  rw [Flat.Cap.ins ⟨0,origin⟩,Flat.Cap.ins (Finset.singleton_nonempty _),Flat.Cap.support_one]
  have h := Flat.Cap.le_support origin g
  simp only [inner_zero_left] at h ⊢
  exact max_le ((le_max_left ..).trans (le_add_of_nonneg_left h))
    (le_add_of_nonneg_right (le_max_right ..))

end LocalMirror.IceLane
