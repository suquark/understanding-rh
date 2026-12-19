module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Masks.Affine
public import RH.Geometry.Approximation.Offers

/-! # Profiles vanishing near the origin -/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

/-- The dummy cost vanishes while every old row dominates both its side
facets and the head. All comparisons at zero are strict. -/
lemma flat_dummyProfile (M : Mask) : Flat M.dummyProfile := by
  refine Flat.checks (fun i : M.Y ⊕ (Σ y, M.J y) =>
    i.elim (fun y => M.headProfile - (M.row y).pl)
      (fun t => (M.side t.1 t.2).pl - (M.row t.1).pl)) ?_ ?_
  · rintro (y|⟨y,j⟩)
    · simpa using M.headProfile_lt y
    · simpa using M.side_lt y j
  intro p hp
  have hh : M.profile p = M.headProfile p := by
    refine le_antisymm (M.profile_le_head p) ?_
    rw [profile, PL.finInf_apply]
    apply le_finInf
    rintro (_|y)
    · exact le_rfl
    exact (sub_nonpos.mp (hp (.inl y))).trans (M.row_le y p)
  have hs (y : M.Y) : M.sideProfile y p = M.row y p := by
    refine le_antisymm ?_ (M.row_le y p)
    rw [sideProfile, PL.finSup_apply]
    apply finSup_le
    rintro (_|j)
    · exact le_rfl
    exact sub_nonpos.mp (hp (.inr ⟨y,j⟩))
  simp [dummyProfile_apply, hh, hs]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
