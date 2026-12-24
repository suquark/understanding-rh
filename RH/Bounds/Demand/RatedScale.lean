-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Geometry.Sharing.Bounds.PaperTests
public import RH.Geometry.Grid.Geodesic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Convex combinations of placements. Both weights can be rounded down. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight WireGeometry Cube
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open OneTarget FinitePrice Certified.Kit.LocalSheet
open scoped Classical Pointwise
namespace Certified.Watch
open Kit
variable {K : Type} [Field K] (Z : Kit K)

theorem paper_interpolate {J : Type} [Nonempty J] (x : Obj K J) (f g : J → Plane)
    {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) (he : 0 < ε) :
    ∀ᶠ p in paper Z, p (Obj.map (a • f + b • g) x) ≤
      a * p (Obj.map f x) + b * p (Obj.map g x) + ε := by
  obtain ⟨A, _, _, e, y, rfl⟩ := Geodesic.finite_source x
  let := Fintype.ofFinite A
  let i := f ∘ e
  let k := g ∘ e
  let m := (a • f + b • g) ∘ e
  let S := Finset.univ.image i ∪ Finset.univ.image k ∪ Finset.univ.image m
  have eq : 1-b = a := by linarith
  simp only [Obj.map_map]
  apply paper_raw Z S
  intro T d inc R
  have si (l) : i l ∈ d.P := inc (by simp [S])
  have sk (l) : k l ∈ d.P := inc (by simp [S])
  have sm (l) : m l ∈ d.P := inc (by simp [S])
  have bet (l) : Pose.Between (Replies.fee d.X)
      ((d.index ∘ i) l) ((d.index ∘ k) l) ((d.index ∘ m) l) b := by
    have mix : m l = (1-b) • i l + b • k l := by rw [eq]; rfl
    simp only [Pose.Between,Replies.fee,Function.comp_apply,d.site (si l),
      d.site (sk l),d.site (sm l)]
    rw [mix,←AffineMap.lineMap_apply_module,dist_left_lineMap,dist_lineMap_right,
      Real.norm_of_nonneg hb,Real.norm_of_nonneg (show 0 ≤ 1-b by linarith)]
    constructor <;> ring
  simp only [Function.comp_apply,Obj.map_map]
  have ans := R.upper (show b ∈ Set.Icc (0:ℝ) 1 from ⟨hb, by linarith⟩)
    (d.index ∘ i) (d.index ∘ k) (d.index ∘ m) bet y he
  rw [eq] at ans
  exact ans

/-- Rational approximations from below can leave unused weight.
Assign that weight to the zero placement, which has price zero. -/
theorem paper_linear {J : Type} [Nonempty J] (x : Obj K J) (f g : J → Plane)
    {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) (he : 0 < ε) :
    ∀ᶠ p in paper Z, p (Obj.map (a • f + b • g) x) ≤
      a * p (Obj.map f x) + b * p (Obj.map g x) + ε := by
  rcases (add_nonneg ha hb).eq_or_lt with hz | ht
  · have ea : a = 0 := by linarith
    have eb : b = 0 := by linarith
    filter_upwards [paper_colocate Z x 0] with p h
    rw [ea,eb,zero_smul,zero_smul,zero_add,zero_mul,zero_mul,zero_add,zero_add]
    exact h.le.trans he.le
  let s := a+b
  let h := (a/s) • f + (b/s) • g
  have ht' : 0 < s := ht
  have add : a/s + b/s = 1 := by rw [← add_div]; exact div_self ht'.ne'
  have eq : s • h + (1-s) • (fun _ : J => (0 : Plane)) = a • f + b • g := by
    change s • h + (1-s) • (0 : J → Plane) = _
    unfold h
    rw [smul_zero,add_zero,smul_add,smul_smul,smul_smul,
      mul_div_cancel₀ _ ht'.ne',mul_div_cancel₀ _ ht'.ne']
  filter_upwards [paper_interpolate Z x f g (div_nonneg ha ht'.le) (div_nonneg hb ht'.le)
      add (half_pos he), paper_interpolate Z x h (fun _ => 0) ht'.le
      (sub_nonneg.mpr (show s ≤ 1 from hs)) (by ring) (half_pos he), paper_colocate Z x 0]
      with p mid low co
  rw [eq,co,mul_zero,add_zero] at low
  have weighted := mul_le_mul_of_nonneg_left mid ht'.le
  rw [mul_add,mul_add,←mul_assoc,←mul_assoc,mul_div_cancel₀ _ ht'.ne',
    mul_div_cancel₀ _ ht'.ne'] at weighted
  change s * p (Obj.map h x) ≤ _ at weighted
  have fee : s * (ε/2) ≤ ε/2 := mul_le_of_le_one_left (half_pos he).le hs
  linarith only [weighted,low,fee]

end Certified.Watch
end
