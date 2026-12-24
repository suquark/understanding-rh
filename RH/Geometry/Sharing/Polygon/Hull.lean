module
public import RH.Geometry.Sharing.Polygon.Subdivision
import Mathlib.Tactic.Linarith

/-! Interpolation inside a segment costs zero. Keep its endpoints
until they have served all their uses, then forget them. -/
@[expose] public noncomputable section
namespace PlanarPrice
open OAI.NumberTheory.Transcendence Tensor Flat Flat.Cap
open scoped RealInnerProductSpace Classical
variable {s : Finset Plane}

lemma on_segment (x y : Plane) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (sum : u+v=1) : perim3 x y (u • x + v • y) = dist x y := by
  have hx : (u • x + v • y) - x = v • (y-x) := by
    rw [show u=1-v by linarith,sub_smul,one_smul,smul_sub]
    abel
  have hy : y - (u • x + v • y) = u • (y-x) := by
    rw [show v=1-u by linarith,sub_smul,one_smul,smul_sub]
    abel
  rw [perim3,dist_comm x y,dist_eq_norm,dist_eq_norm,dist_eq_norm,hx,hy,norm_smul,
    norm_smul,Real.norm_of_nonneg hu,Real.norm_of_nonneg hv]
  linarith only [congrArg (· * ‖y-x‖) sum]

lemma fixed_width {z : Plane} (hz : z ∈ convexHull ℝ (s : Set Plane))
    {t : Finset Plane} (ht : t.Nonempty) (sub : s ⊆ t) :
    width (insert z t) = width t := by
  have eq : support (insert z t) = support t := by
    ext g
    rw [ins ht,max_eq_right]
    have half : Convex ℝ {x : Plane | ⟪x,g⟫ ≤ support t g} := by
      simp_rw [real_inner_comm g]
      exact convex_halfSpace_le (innerSL ℝ g).toLinearMap.isLinear _
    exact convexHull_min (fun _ h => le_support (sub h) g) half hz
  exact congrArg ArcCost.amount eq

lemma inside (hs : s.Nonempty) {z : Plane} (hz : z ∈ convexHull ℝ (s : Set Plane)) :
    Chain s (insert z s) := by
  let U := {x : Plane | x ∈ convexHull ℝ (s : Set Plane) ∧
    ∀ t : Finset Plane, s ⊆ t → Chain t (insert x t)}
  have sub : (s : Set Plane) ⊆ U := by
    intro x h
    refine ⟨subset_convexHull ℝ _ h,fun t st => ?_⟩
    rw [Finset.insert_eq_of_mem (st h)]
    exact .refl _
  have cv : Convex ℝ U := by
    intro x hx y hy u v hu hv sum
    have hz' := convex_convexHull ℝ (s : Set Plane) hx.1 hy.1 hu hv sum
    refine ⟨hz', fun t st => ?_⟩
    have sx := st.trans (Finset.subset_insert x t)
    refine .trans (hx.2 t st) (.trans (hy.2 _ sx)
      (.one (a:=x) (b:=y) (c:=u • x + v • y) ⟨?_,?_,?_,?_⟩))
    · simp
    · simp
    · exact Finset.insert_subset_insert _ ((Finset.subset_insert x t).trans (Finset.subset_insert ..))
    · rw [on_segment _ _ hu hv sum,fixed_width hz' (hs.mono st) st,
        fixed_width hy.1 (hs.mono sx) sx,fixed_width hx.1 (hs.mono st) st,sub_self,sub_self]
  exact (convexHull_min sub cv hz).2 s (Finset.Subset.refl s)

theorem grow (hs : s.Nonempty) (t : Finset Plane) : Chain s (s ∪ t) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.union_empty]; exact .refl s
  | @insert z t _ ih =>
    have ht := hs.mono (Finset.subset_union_left (s₁:=s) (s₂:=t))
    rw [Finset.union_insert]
    apply ih.trans
    by_cases h : z ∈ convexHull ℝ (↑(s ∪ t : Finset Plane) : Set Plane)
    · exact inside ht h
    · exact outside ht h

end PlanarPrice
end
