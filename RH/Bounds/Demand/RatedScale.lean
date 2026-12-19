module
public import RH.Geometry.Sharing.Bounds.PaperTests
public import RH.Geometry.Grid.Geodesic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The price of a placement is sublinear in its coordinates.
A segment from the origin gives contractions. The half inequality
then gives all dilations. Take the midpoint of two dilated placements
to price any nonnegative linear combination. -/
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

lemma paper_ray (x : Obj K Plane) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ p in paper Z, p (Obj.map (t • ·) x) ≤ t * p x + ε := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ)<2)
  induction n generalizing t ε with
  | zero =>
    rw [pow_zero] at hn
    filter_upwards [paper_interpolate Z x id (fun _ => 0) ht (sub_nonneg.mpr hn.le)
        (by ring) pos, paper_colocate Z x 0] with p h hz
    have mix : t • (id : Plane → Plane) + (1-t) • (fun _ => (0:Plane)) = (t • ·) := by
      funext; simp
    rw [mix,hz,mul_zero,add_zero,Obj.map_id] at h
    exact h
  | succ n ih =>
    have small : t/2 < 2^n := (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      (by rw [←pow_succ]; exact hn)
    have same : halfOf (Obj.map (t • ·) x) = Obj.map ((t/2) • ·) x := by
      rw [halfOf,Obj.map_map]
      congr 2
      funext a
      simp only [Function.comp_apply,smul_smul,one_mul,div_eq_mul_inv,mul_comm]
    have e : 0 < ε/4 := by positivity
    filter_upwards [paper_half Z (Obj.map (t • ·) x) e,ih (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)) e small] with p h r
    rw [same] at h
    linarith only [h,r]

theorem paper_linear {J : Type} [Nonempty J] (x : Obj K J) (f g : J → Plane)
    {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 < ε) :
    ∀ᶠ p in paper Z, p (Obj.map (a • f + b • g) x) ≤
      a * p (Obj.map f x) + b * p (Obj.map g x) + ε := by
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  filter_upwards [paper_interpolate Z x ((2*a) • f) ((2*b) • g) h h
      (by norm_num) (half_pos he),
    paper_ray Z (Obj.map f x) (t:=2*a) (by positivity) (half_pos he),
    paper_ray Z (Obj.map g x) (t:=2*b) (by positivity) (half_pos he)] with p mid l r
  have e (c : ℝ) (v : J → Plane) : (1/2:ℝ) • ((2*c) • v) = c • v := by
    rw [smul_smul,show (1/2:ℝ)*(2*c)=c by ring]
  rw [e,e] at mid
  rw [Obj.map_map] at l r
  change p (Obj.map ((2*a) • f) x) ≤ _ at l
  change p (Obj.map ((2*b) • g) x) ≤ _ at r
  linarith only [mid,l,r]

end Certified.Watch
end
