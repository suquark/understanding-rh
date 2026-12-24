module
public import Supplement.Copy.Advance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! A separating direction gives a strictly positive increment. A small triangle already detects it. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open UniformDigits.Line Finset Filter Real
open scoped Classical RealInnerProductSpace
namespace LineCriterion

open Flat.Cap PlanarPrice

lemma altitude (a c : Plane) (h : ⟪c,a⟫ = 0) (hc : c ≠ 0) :
    Flat.width {a,-a} < Flat.width {c,a,-a} := by
  have hsq : 0 < ‖c‖^2 := by positivity
  have ht : ‖a‖ < dist c a := by
    rw [dist_eq_norm]
    nlinarith only [norm_sub_sq_real c a,h,hsq,norm_nonneg a,norm_nonneg (c-a)]
  have ht' : ‖a‖ < dist c (-a) := by
    rw [dist_eq_norm,sub_neg_eq_add]
    nlinarith only [norm_add_sq_real c a,h,hsq,norm_nonneg a,norm_nonneg (c+a)]
  have ha : dist a (-a) ≤ ‖a‖ + ‖a‖ := by
    simpa using dist_triangle a 0 (-a)
  rw [width_pair,width_triangle,perim3]
  linarith only [ha,ht,ht',dist_comm (-a) c,dist_comm a (-a),dist_comm c a]

lemma width_strict {s : Finset Plane} (hs : 0 ∈ s) (g d : Plane)
    (low : ∀ x ∈ s, ⟪x,g⟫ < ⟪d,g⟫) :
    (Cell.hull s).width < (Cell.hull (insert d s)).width := by
  have live : s.Nonempty := ⟨0,hs⟩
  have ng : g ≠ 0 := fun e => by simpa [e] using low 0 hs
  have pg : 0 < ‖g‖^2 := by positivity
  let α (x : Plane) := ⟪d-x,g⟫ / ‖g‖^2
  let β (x : Plane) := ⟪d-x,orth g⟫ / ‖g‖^2
  obtain ⟨l,hl,least⟩ := s.exists_min_image α live
  obtain ⟨r,hr,large⟩ := s.exists_max_image (fun x => |β x|) live
  let c := α l • g
  let a := |β r| • orth g
  have pos : 0 < α l := by
    unfold α
    rw [inner_sub_left]
    exact div_pos (sub_pos.mpr (low _ hl)) pg
  have gap : Flat.width {a,-a} < Flat.width {c,a,-a} := by
    refine altitude a c ?_ (smul_ne_zero pos.ne' ng)
    have o : ⟪g,orth g⟫ = 0 := by
      simp [orth,PiLp.inner_apply,Fin.sum_univ_two]; ring
    simp [a,c,real_inner_smul_left,real_inner_smul_right,o]
  have bound : Flat.width {c,a,-a} + Flat.width s ≤
      Flat.width {a,-a} + Flat.width (insert d s) := by
    refine ((planar _).add (planar _)).compare ((planar _).add (planar _)) ?_
    intro u
    rw [ins (insert_nonempty ..),ins (singleton_nonempty _),support_one,
      inner_neg_left,←abs_eq_max_neg,ins live]
    by_cases pays : ⟪c,u⟫ ≤ |⟪a,u⟫|
    · rw [max_eq_right pays]; gcongr; exact le_max_right ..
    rw [max_eq_left (le_of_not_ge pays)]
    obtain ⟨x,hx,win⟩ := exists_mem_eq_sup' live (fun x => ⟪x,u⟫)
    rw [Flat.Cap.support,dite_eq_left live,win]
    have above : 0 ≤ ⟪g,u⟫ := by
      change ¬ ⟪α l • g,u⟫ ≤ _ at pays
      rw [real_inner_smul_left] at pays
      exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (le_of_not_ge pays)) pos
    have eq : ⟪d-x,u⟫ = α x * ⟪g,u⟫ + β x * ⟪orth g,u⟫ := by
      have e := projection (d-x) u g
      unfold α β
      field_simp
      linarith only [e]
    have los : -( |β r| * |⟪orth g,u⟫| ) ≤ β x * ⟪orth g,u⟫ := by
      refine le_trans ?_ (neg_abs_le _)
      rw [abs_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (large _ hx) (abs_nonneg _))
    rw [inner_sub_left] at eq
    change ⟪α l • g,u⟫ + _ ≤ |⟪|β r| • orth g,u⟫| + _
    rw [real_inner_smul_left,real_inner_smul_left,abs_mul,abs_abs]
    linarith only [eq,los,mul_le_mul_of_nonneg_right (least _ hx) above,
      le_max_left ⟪d,u⟫ ⟪x,u⟫]
  rw [Cell.width_hull_of_zero_mem hs, Cell.width_hull_of_zero_mem (mem_insert_of_mem hs)]
  linarith only [gap,bound]

end LineCriterion
end
