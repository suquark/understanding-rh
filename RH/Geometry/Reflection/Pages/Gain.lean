module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Pages.Cross
public import RH.Digits.Recovery.Lower.Rate
public import RH.Digits.Recovery.Lower.Budget
public import RH.Digits.Recovery.Geometry.Defs
public import RH.Geometry.Width.Width
import RH.Geometry.Width.Axis
import RH.Geometry.Integration.Width
import RH.Tensor.Layout.Geometry
import Mathlib.Tactic.Linarith

/-! The same triangle increment controls the angular charge and the reflected width. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror Resonance Secant
open Flat.Cap ArcCost
open scoped RealInnerProductSpace Classical
namespace PriceTriangle
variable {q : ℕ} (p : Params q)
def triangle (A B : Plane) := (Cell.seg A ⊔ Cell.seg B).width - (Cell.seg A).width

def leftTip (w : ℝ) : Plane := !₂[-w, 0]

def price (p : Params q) : ℝ := triangle (leftTip p.W) revealSite

lemma triangleByEdges (A B : Plane) :
    triangle A B = (‖A-B‖ + ‖B‖ - ‖A‖) / 2 := by
  rw [triangle,Cell.width_seg, ← Cell.hull_singleton B, ← Cell.hull_insert, Cell.width_hull,
    width_triangle,perim3,dist_zero_left,dist_zero_right,dist_eq_norm]; ring

lemma value (A B : Plane) :
    Has (fun P => max (⟪B,P⟫ - max ⟪A,P⟫ 0) 0) (triangle A B) := by
  unfold triangle
  convert ((Cell.seg A ⊔ Cell.seg B).angular_eval.sub (Cell.seg A).angular_eval) using 1
  funext P
  rw [Cell.support_sup, PL.sup_apply,Cell.support_seg,Cell.support_seg]
  grind

/-- Both widths are half-perimeters. The segment from the reflected
point to the top vertex passes through the origin. -/
theorem mirrorExact :
    Flat.width (mirrorTriangle p.T p.W) - Flat.width p.Kinsites = triangle p.lowerSite reflected := by
  let U : Plane := !₂[p.W,p.W]
  have h : U = (-p.W) • reflected := by ext i; fin_cases i <;> simp [U,reflected]
  have between : dist U reflected = dist U 0 + ‖reflected‖ := by
    rw [dist_zero_right, dist_eq_norm, h, show (-p.W) • reflected - reflected = (-p.W-1) • reflected by rw [sub_smul, one_smul],
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_neg (by linarith [p.W_pos] : -p.W - 1 < 0), abs_neg, abs_of_pos p.W_pos]
    ring
  change Flat.width {reflected,p.lowerSite,U} - Flat.width {p.lowerSite,0,U} = _
  rw [width_triangle, width_triangle, perim3, perim3, triangleByEdges, between,
    dist_comm reflected p.lowerSite, dist_comm U p.lowerSite, dist_comm 0 U,
    dist_zero_right p.lowerSite, dist_eq_norm p.lowerSite reflected]
  ring

lemma revealNorm : ‖revealSite‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _),plane_norm_sq]
  norm_num [revealSite]

lemma reflectedNorm : ‖reflected‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _),plane_norm_sq]
  norm_num [reflected]

lemma ceiling : price p ≤ mirrorRate + 1 / (2*p.W) := by
  let A := leftTip p.W
  have ha : ‖A‖ = p.W := by
    rw [← Real.sqrt_sq (norm_nonneg A),plane_norm_sq]
    simp [A,leftTip,Real.sqrt_sq p.W_pos.le]
  have hb : ‖A - revealSite‖^2 = (p.W - 1)^2+1 := by
    rw [plane_norm_sq]; simp [A,leftTip,revealSite]; ring
  have hc : 1 ≤ ‖A - revealSite‖ := by
    simpa [A,leftTip,revealSite] using (A - revealSite).norm_apply_le 1
  have h : ‖A - revealSite‖ - (p.W - 1) ≤ 1 / p.W := by
    rw [le_div_iff₀ p.W_pos]
    nlinarith only [hb,hc,sq_nonneg (‖A - revealSite‖ - 1),p.W_pos]
  change triangle A revealSite ≤ _
  rw [triangleByEdges,ha,revealNorm,mirrorRate,show 1/(2*p.W) = (1/p.W)/2 by ring]
  linarith

lemma floor : mirrorRate - 1 / (2*p.T) ≤ Flat.width (mirrorTriangle p.T p.W) - Flat.width p.Kinsites := by
  let Z := p.lowerSite
  have ht := p.T_pos
  have hw := p.W_pos
  have hw' : 0 < p.W * p.T := mul_pos hw ht
  have hv : p.W * p.T ≤ ‖Z‖ := by
    have h := Z.norm_apply_le 0
    change ‖-p.W * p.T‖ ≤ ‖Z‖ at h
    rwa [Real.norm_eq_abs,neg_mul,abs_neg,abs_of_pos hw'] at h
  have he : ⟪Z,reflected⟫ = p.W*(p.T+1) := by
    simp [Z,Params.lowerSite,plane_inner,reflected]; ring
  have h : ‖Z‖ - ‖Z-reflected‖ ≤ 1 + 1/p.T := by
    apply le_of_mul_le_mul_left _ (lt_of_lt_of_le hw' hv)
    have h₁ := real_inner_le_norm Z (Z - reflected)
    rw [inner_sub_right,real_inner_self_eq_norm_sq,he] at h₁
    have h₂ := mul_le_mul_of_nonneg_right hv (show 0 ≤ 1+1/p.T by positivity)
    rw [show p.W * p.T * (1+1/p.T) = p.W*(p.T+1) by
      rw [mul_assoc,mul_add,mul_one,mul_one_div,div_self ht.ne']] at h₂
    linarith
  rw [mirrorExact,triangleByEdges,reflectedNorm,mirrorRate,show 1/(2*p.T) = (1/p.T)/2 by ring]
  change _ ≤ (‖Z - reflected‖ + _ - ‖Z‖)/2
  linarith only [h]

end PriceTriangle
end
