module
public import RH.Prices.Requests.DegreeStep
public import RH.Prices.Requests.Conditions
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open OneTarget FinitePrice
open Certified.Watch
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet
variable {K : Type} [Field K] {B : Kit K} {T : Obj K Plane} {ε : ℝ}

lemma Replies.colocate {I J : Type} [Fintype I] {X : I → Plane}
    (r : Replies B X) (x : Obj K J) (a : I) :
    ∀ᶠ w in atTop, r.price w (Obj.map (fun _ => a) x) = 0 := by
  obtain ⟨V,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj]
  have h : (V.lay.map (fun _ => a)).At a V.val :=
    fun _ _ e => congrArg V.val (V.lay.separate (fun i => e i rfl))
  filter_upwards [r.res (Obj.Res.pure (r := V.map (fun _ => a)) one_ne_zero h.pure),r.unit]
    with w p q
  exact le_antisymm (p.trans_eq q) (r.nn w _)

def frame (x : Obj K Plane) : Finset Plane :=
  (root x).P ∪ (root x).P.image ((1/2:ℝ) • ·)

/-- Only the source sites, their midpoints and the origin are used. -/
lemma upper_half (x : Obj K Plane) (pos : 0 < ε)
    (d : Sites T) (inc : frame x ⊆ d.P) (r : Replies B d.X) :
    ∀ᶠ w in atTop, r.price w (Obj.map d.index (halfOf x)) ≤
      r.price w (Obj.map d.index x) / 2 + ε := by
  let p := fun _ : (root x).SlotOf => d.index 0
  let q := d.index ∘ (root x).X
  let z := d.index ∘ ((1/2:ℝ) • ·) ∘ (root x).X
  have mid (i) : Pose.Between (Replies.fee d.X) (p i) (q i) (z i) (1/2) := by
    have i₀ : (root x).X i ∈ (root x).P := ((root x).order i).property
    have j : (root x).X i ∈ d.P := inc (Finset.mem_union_left _ i₀)
    have j' : (1/2:ℝ) • (root x).X i ∈ d.P :=
      inc (Finset.mem_union_right _ (Finset.mem_image_of_mem _ i₀))
    simp only [Pose.Between,Replies.fee,p,q,z,Function.comp_apply,d.site d.hub,d.site j,d.site j']
    have m : (1/2:ℝ) • (root x).X i = AffineMap.lineMap 0 ((root x).X i) (1/2:ℝ) := by
      simp [AffineMap.lineMap_apply_module]
    rw [m,dist_left_lineMap,dist_lineMap_right,Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by norm_num)]
    constructor <;> ring
  have low := r.upper (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    p q z mid (root x).lift pos
  have e₁ : Obj.map q (root x).lift = Obj.map d.index x := by
    unfold q
    rw [← Obj.map_map,(root x).place]
  have e₂ : Obj.map z (root x).lift = Obj.map d.index (halfOf x) := by
    unfold z
    rw [← Obj.map_map,← Obj.map_map,(root x).place]
    rfl
  filter_upwards [low,r.colocate (root x).lift (d.index 0)] with w a b
  rw [e₁,e₂,show r.price w (Obj.map p (root x).lift) = 0 from b] at a
  linarith only [a]

/-- The target may have arbitrarily many other factors. Only the complement
of the requested one needs a midpoint upper bound. -/
theorem Forces.factor (nz : T ≠ 0) (x : Obj K Plane) (dvd : x ∣ T) (pos : 0 < ε) :
    Forces B T ε (fun v => v x / 2 ≤ v (halfOf x) + ε) := by
  obtain ⟨y,rfl⟩ := dvd
  obtain ⟨nx,ny⟩ := mul_ne_zero_iff.mp nz
  intro t
  let S := Finset.univ.image (fun i => (1/2:ℝ) • t.d.X i)
  refine ⟨S ∪ frame y,fun d sub r => ?_⟩
  have inc (i) : (1/2:ℝ) • t.d.X i ∈ d.P :=
    sub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have product (a b : Obj K Plane) (ha : a ≠ 0) (hb : b ≠ 0) :
      ∀ᶠ w in atTop, r.price w (Obj.map d.index (a*b)) =
        r.price w (Obj.map d.index a) + r.price w (Obj.map d.index b) := by
    rw [map_mul]
    exact r.mul ((Obj.map_eq_zero _ _).not.mpr ha) ((Obj.map_eq_zero _ _).not.mpr hb)
  filter_upwards [half_replay t d inc r,upper_half y (half_pos pos) d (Finset.subset_union_right.trans sub) r,
    product x y nx ny,product (halfOf x) (halfOf y)
      ((Obj.map_eq_zero _ _).not.mpr nx) ((Obj.map_eq_zero _ _).not.mpr ny)] with w low b high hh
  intro v cap
  have eq : halfOf (x*y) = halfOf x * halfOf y := map_mul _ _ _
  rw [eq,hh] at low
  dsimp only [v,Function.comp_apply] at cap ⊢
  rw [high] at cap
  linarith only [cap,low,b]

end Certified.Kit.LocalSheet
