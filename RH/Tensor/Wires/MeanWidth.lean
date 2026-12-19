-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Tensor.Layout.Geometry
open scoped RealInnerProductSpace Classical Pointwise

namespace OAI.LinearAlgebra.SpectralBooks
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Support function of a finite nonempty set of sites. -/
def support (S : Finset Plane) (hS : S.Nonempty) (u : Plane) : ℝ :=
  S.sup' hS (fun x ↦ ⟪u, x⟫)

theorem support_insert (S : Finset Plane) (hS : S.Nonempty) (v u : Plane) :
    support (insert v S) (Finset.insert_nonempty v S) u =
      max ⟪u, v⟫ (support S hS u) :=
  Finset.sup'_insert hS _

theorem support_smul (S : Finset Plane) (hS : S.Nonempty) (u : Plane) {a : ℝ} (ha : 0 ≤ a) :
    support (S.image (a • ·)) (hS.image _) u = a * support S hS u := by
  unfold support
  rw [Finset.sup'_image]
  simpa only [Function.comp_apply, real_inner_smul_right] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm

/-- Support functions add under Minkowski addition of finite configurations. -/
theorem support_add (S T : Finset Plane) (hS : S.Nonempty) (hT : T.Nonempty) (u : Plane) :
    support (S + T) (hS.add hT) u = support S hS u + support T hT u := by
  unfold support
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_right]
    exact add_le_add (S.le_sup' (fun v ↦ ⟪u, v⟫) hx) (T.le_sup' (fun v ↦ ⟪u, v⟫) hy)
  · obtain ⟨x, hx, ex⟩ := Finset.exists_mem_eq_sup' hS (fun v ↦ ⟪u, v⟫)
    obtain ⟨y, hy, ey⟩ := Finset.exists_mem_eq_sup' hT (fun v ↦ ⟪u, v⟫)
    rw [ex, ey, ← inner_add_right]
    exact (S + T).le_sup' (fun v ↦ ⟪u, v⟫) (Finset.add_mem_add hx hy)

theorem support_union_of_subset_convexHull {S T : Finset Plane} (hS : S.Nonempty)
    (hT : (T : Set Plane) ⊆ convexHull ℝ (S : Set Plane)) (u : Plane) :
    support (S ∪ T) (hS.mono Finset.subset_union_left) u = support S hS u := by
  have hc : Convex ℝ {v : Plane | ⟪u, v⟫ ≤ support S hS u} :=
    convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _
  have hbound : (S : Set Plane) ⊆ {v : Plane | ⟪u, v⟫ ≤ support S hS u} :=
    fun _ hx ↦ Finset.le_sup' (fun w : Plane ↦ ⟪u, w⟫) hx
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hbound h
    · exact convexHull_min hbound hc (hT h)
  · apply Finset.sup'_le
    intro x hx
    exact Finset.le_sup' _ (Finset.mem_union_left T hx)
end
end OAI.LinearAlgebra.SpectralBooks

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.LinearAlgebra.SpectralBooks
open OAI.NumberTheory.Transcendence.Tensor

noncomputable abbrev W := Flat.width

variable {S T : Finset Plane}

theorem W_eq (h : S.Nonempty) : ArcCost.Has (support S h) (W S) := by
  convert Flat.Cap.planar S using 1
  funext P
  rw [Flat.Cap.support,dite_eq_left h,support]
  exact congrArg _ (funext fun x => real_inner_comm ..)

theorem W_triangle (a b c : Plane) :
    W {a, b, c} = (dist a b + dist b c + dist c a) / 2 := Flat.Cap.width_triangle ..

theorem W_pair (a b : Plane) : W {a,b} = dist a b := Flat.Cap.width_pair ..

@[simp] theorem W_singleton (a : Plane) : W {a} = 0 := by simpa using W_pair a a

theorem W_add (hs : S.Nonempty) (ht : T.Nonempty) : W (S + T) = W S + W T := by
  apply (W_eq (hs.add ht)).unique
  rw [funext (support_add S T hs ht)]
  exact (W_eq hs).add (W_eq ht)

theorem W_image_smul (S : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    W (S.image (a • ·)) = a * W S := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  apply (W_eq (hs.image _)).unique
  rw [show support (S.image (a • ·)) (hs.image _) = (fun P => a * support S hs P) by funext u;exact support_smul S hs u ha]
  exact (W_eq hs).scale a

theorem W_translate (S : Finset Plane) (a : Plane) : W (S.image (a + ·)) = W S := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  rw [show S.image (a + ·) = {a} + S by
    ext; simp only [Finset.mem_image, Finset.mem_add, Finset.mem_singleton, exists_eq_left],
    W_add (Finset.singleton_nonempty _) hs, W_singleton, zero_add]

theorem W_union_of_subset (hs : S.Nonempty)
    (ht : (T : Set Plane) ⊆ convexHull ℝ (S : Set Plane)) : W (S ∪ T) = W S := by
  apply (W_eq (hs.mono Finset.subset_union_left)).unique
  rw [funext (support_union_of_subset_convexHull hs ht)]
  exact W_eq hs

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
