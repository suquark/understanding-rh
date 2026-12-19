module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Width.Axis
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.FinitePlane

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace Classical

/-- A finite family of strict lower and upper bounds has a common solution
unless one of the lower bounds meets or exceeds one of the upper bounds. -/
private lemma cut {ι : Type} (L U : Finset ι) (r : ι → ℝ) :
    (∃ t : ℝ, (∀ i ∈ L, r i < t) ∧ (∀ j ∈ U, t < r j)) ∨
    ∃ i ∈ L, ∃ j ∈ U, r j ≤ r i := by
  by_cases hL : L.Nonempty
  · obtain ⟨i,hi,hl⟩ := L.exists_max_image r hL
    by_cases hU : U.Nonempty
    · obtain ⟨j,hj,hu⟩ := U.exists_min_image r hU
      rcases lt_or_ge (r i) (r j) with h|h
      · exact .inl ⟨(r i + r j)/2,fun a ha => (hl a ha).trans_lt (by linarith),
          fun b hb => lt_of_lt_of_le (by linarith) (hu b hb)⟩
      · exact .inr ⟨i,hi,j,hj,h⟩
    · exact .inl ⟨r i+1,fun a ha => (hl a ha).trans_lt (by linarith),
        fun b hb => (hU ⟨b,hb⟩).elim⟩
  · by_cases hU : U.Nonempty
    · obtain ⟨j,_,hu⟩ := U.exists_min_image r hU
      exact .inl ⟨r j-1, fun a ha => (hL ⟨a,ha⟩).elim,
        fun b hb => lt_of_lt_of_le (by linarith) (hu b hb)⟩
    · exact .inl ⟨0,fun a ha => (hL ⟨a,ha⟩).elim,fun b hb => (hU ⟨b,hb⟩).elim⟩

private lemma strictHalf (P : Plane) (r : ℝ) : Convex ℝ {y : Plane | ⟪y,P⟫ < r} := by
  simp_rw [real_inner_comm P]
  exact convex_halfSpace_lt (innerSL ℝ P).toLinearMap.isLinear _

/-- For the normal (c,t) each vertex gives a strict lower bound, an upper
bound, or an inequality independent of t. A failed test yields a point
of the hull on the horizontal line through x. -/
lemma test (s : Finset Plane) (x : Plane) (c : ℝ) :
    (∃ t : ℝ, ∀ y ∈ convexHull ℝ (s : Set Plane), ⟪y,!₂[c,t]⟫ < ⟪x,!₂[c,t]⟫) ∨
    (∃ y ∈ convexHull ℝ (s : Set Plane), y 1 = x 1 ∧ (x 0-y 0)*c ≤ 0) := by
  let r (y : Plane) := (x 0-y 0)*c/(y 1-x 1)
  by_cases fail : ∃ y ∈ s, y 1 = x 1 ∧ (x 0-y 0)*c ≤ 0
  · obtain ⟨y,hy,eq,e⟩ := fail
    exact .inr ⟨y,subset_convexHull ℝ _ hy,eq,e⟩
  rcases cut (s.filter fun y => y 1 < x 1) (s.filter fun y => x 1 < y 1) r with
      ⟨t,lo,hi⟩ | ⟨a,ha,b,hb,h⟩
  · refine .inl ⟨t,convexHull_min ?_ (strictHalf !₂[c,t] ⟪x,!₂[c,t]⟫)⟩
    intro y hy
    change ⟪y,!₂[c,t]⟫ < ⟪x,!₂[c,t]⟫
    rw [plane_inner,plane_inner]
    change y 0*c+y 1*t < x 0*c+x 1*t
    rcases lt_trichotomy (y 1) (x 1) with e|e|e
    · have u := (div_lt_iff_of_neg (sub_neg.mpr e)).mp (lo y (Finset.mem_filter.mpr ⟨hy,e⟩))
      linarith only [u]
    · have u := lt_of_not_ge (fun le => fail ⟨y,hy,e,le⟩)
      rw [e]
      linarith only [u]
    · have u := (lt_div_iff₀ (sub_pos.mpr e)).mp (hi y (Finset.mem_filter.mpr ⟨hy,e⟩))
      linarith only [u]
  · obtain ⟨ha,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,eb⟩ := Finset.mem_filter.mp hb
    let u := (b 1-x 1)/(b 1-a 1)
    let v := (x 1-a 1)/(b 1-a 1)
    have d : 0 < b 1-a 1 := sub_pos.mpr (ea.trans eb)
    have eq : u+v = 1 := by unfold u v; field_simp; ring
    have m := convex_convexHull ℝ (s : Set Plane) (subset_convexHull ℝ _ ha)
      (subset_convexHull ℝ _ hb) (div_pos (sub_pos.mpr eb) d).le
        (div_pos (sub_pos.mpr ea) d).le eq
    refine .inr ⟨u • a + v • b,m,?_,?_⟩
    · change u*a 1+v*b 1=x 1
      unfold u v
      field_simp
      ring
    · change (x 0 - (u*a 0 + v*b 0))*c ≤ 0
      unfold r at h
      rw [le_div_iff_of_neg (sub_neg.mpr ea),div_mul_eq_mul_div,
        le_div_iff₀ (sub_pos.mpr eb)] at h
      unfold u v
      field_simp
      linarith only [h]

/-- Two one-dimensional tests give strict separation.  On failure the
point is a convex combination of at most four entries of s. -/
theorem decideHull (s : Finset Plane) (x : Plane) :
    (∃ P : Plane, ∀ y ∈ convexHull ℝ (s : Set Plane), ⟪y,P⟫ < ⟪x,P⟫) ∨
      x ∈ convexHull ℝ (s : Set Plane) := by
  rcases test s x 1 with ⟨t,h⟩ | ⟨a,ha,ea,ya⟩
  · exact .inl ⟨!₂[1,t],h⟩
  rcases test s x (-1) with ⟨t,h⟩ | ⟨b,hb,eb,yb⟩
  · exact .inl ⟨!₂[-1,t],h⟩
  right
  have ax : x 0 ≤ a 0 := by linarith only [ya]
  have bx : b 0 ≤ x 0 := by linarith only [yb]
  rcases (bx.trans ax).eq_or_lt with e|e
  · have eq : a = x := by
      ext i
      fin_cases i
      · exact le_antisymm (e.ge.trans bx) ax
      · exact ea
    exact eq ▸ ha
  have d := sub_pos.mpr e
  let u := (x 0-b 0)/(a 0-b 0)
  let v := (a 0-x 0)/(a 0-b 0)
  have uv : u+v = 1 := by unfold u v; field_simp; ring
  have eq : u • a + v • b = x := by
    ext i
    fin_cases i
    · change u*a 0+v*b 0=x 0
      unfold u v
      field_simp
      ring
    · change u*a 1+v*b 1=x 1
      rw [ea,eb,←add_mul,uv,one_mul]
  rw [←eq]
  exact convex_convexHull ℝ _ ha hb (div_nonneg (sub_nonneg.mpr bx) d.le)
    (div_nonneg (sub_nonneg.mpr ax) d.le) uv

theorem separate {s : Finset Plane} {x : Plane}
    (hx : x ∉ convexHull ℝ (s : Set Plane)) :
    ∃ P : Plane, ∀ y ∈ convexHull ℝ (s : Set Plane), ⟪y,P⟫ < ⟪x,P⟫ :=
  (decideHull s x).resolve_right hx

/-- Adding just one point on the boundary of an open half-space preserves convexity. -/
private lemma tipped (x P : Plane) :
    Convex ℝ {y : Plane | y = x ∨ ⟪y,P⟫ < ⟪x,P⟫} := by
  apply convex_iff_forall_pos.mpr
  rintro y (rfl|hy) z (rfl|hz) a b ha hb hab
  · exact Or.inl (by rw [←add_smul,hab,one_smul])
  · right
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    linarith only [mul_lt_mul_of_pos_left hz hb,congrArg (fun t => t*⟪y,P⟫) hab]
  · right
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    linarith only [mul_lt_mul_of_pos_left hy ha,congrArg (fun t => t*⟪z,P⟫) hab]
  · right
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    linarith only [mul_lt_mul_of_pos_left hy ha,mul_lt_mul_of_pos_left hz hb,
      congrArg (fun t => t*⟪x,P⟫) hab]

lemma exposed_vertex {s : Finset Plane} {x : Plane} (hx : x ∈ s)
    (h : x ∉ convexHull ℝ (s.erase x : Set Plane)) :
    x ∈ (convexHull ℝ (s : Set Plane)).extremePoints ℝ := by
  obtain ⟨P,hP⟩ := separate h
  let K := convexHull ℝ (s : Set Plane)
  have hc : Convex ℝ K := convex_convexHull ..
  have inc : K ⊆ {y : Plane | y = x ∨ ⟪y,P⟫ < ⟪x,P⟫} := by
    refine convexHull_min ?_ (tipped x P)
    intro y hy
    by_cases eq : y = x
    · exact Or.inl eq
    · exact Or.inr (hP y (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨eq,hy⟩)))
  have d : K \ {x} = K ∩ {y : Plane | ⟪y,P⟫ < ⟪x,P⟫} := by
    ext y
    constructor
    · rintro ⟨hy,ne⟩
      exact ⟨hy,(inc hy).resolve_left ne⟩
    · rintro ⟨hy,e⟩
      refine ⟨hy,?_⟩
      rintro rfl
      exact lt_irrefl ⟪y,P⟫ e
  rw [hc.mem_extremePoints_iff_convex_sdiff]
  exact ⟨subset_convexHull ℝ _ hx, d.symm ▸ hc.inter (strictHalf ..)⟩

/-- Repeatedly erase a redundant point. Every entry of the terminal list
has a strict separating direction from all the other entries. -/
theorem hull_vertices (s : Finset Plane) :
    convexHull ℝ ((convexHull ℝ (s : Set Plane)).extremePoints ℝ) =
      convexHull ℝ (s : Set Plane) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ x ∈ s, x ∈ convexHull ℝ (s.erase x : Set Plane)
    · obtain ⟨x,hx,inside⟩ := h
      have eq : convexHull ℝ (s.erase x : Set Plane) = convexHull ℝ (s : Set Plane) := by
        refine le_antisymm (convexHull_mono (Finset.coe_subset.mpr (s.erase_subset x)))
          (convexHull_min ?_ (convex_convexHull ..))
        intro y hy
        by_cases e : y = x
        · exact e.symm ▸ inside
        · exact subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨e,hy⟩)
      rw [←eq]
      exact ih _ (Finset.erase_ssubset hx)
    · have eq : (convexHull ℝ (s : Set Plane)).extremePoints ℝ = (s : Set Plane) :=
        Set.Subset.antisymm extremePoints_convexHull_subset fun x hx =>
          exposed_vertex hx (fun p => h ⟨x,hx,p⟩)
      rw [eq]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.FinitePlane
