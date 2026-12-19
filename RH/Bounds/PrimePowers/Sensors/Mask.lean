module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Sensors.Tent
public import RH.Coefficients.Masks.Basic
public import RH.Geometry.Width.Axis

/-! # Sensor as mask -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.Transcendence.Tensor

/-- Line as an affine facet on the plane. -/
def Line.pair (l : Line) : Pair := ⟨l.a • axis, l.b⟩

@[simp] lemma Line.pair_apply (l : Line) (P : Plane) : l.pair P = l (P 0) := by
  simp [pair, apply, real_inner_smul_left]

@[simp] lemma Line.pair_site (l : Line) : l.pair.site = l.a • axis := rfl
@[simp] lemma Line.pair_b (l : Line) : l.pair.b = l.b := rfl

namespace Tent

variable (t : Tent)

/-- Two-clause mask: increasing branch is the head clause,
decreasing branch the unique side clause. -/
abbrev mask : Mask where
  Y := Unit
  I := t.I
  J _ := t.J
  row _ := t.row.pair
  head i := (t.head i).pair
  side _ j := (t.side j).pair
  head_lt i _ := t.head_lt i
  side_lt _ j := t.side_lt j

@[simp] lemma mask_headProfile (P : Plane) :
    t.mask.headProfile P = t.f (P 0) := by
  simp [Mask.headProfile, mask, f, finSup_eq_sup']

@[simp] lemma mask_sideProfile (y) (P : Plane) :
    t.mask.sideProfile y P = t.g (P 0) := by
  apply eq_of_forall_ge_iff
  intro
  simp [Mask.sideProfile, Option.forall, g_le, mask, Mask.sideFacet]

@[simp] lemma mask_profile (P : Plane) :
    t.mask.profile P = t.W (P 0) := by
  apply eq_of_forall_le_iff
  intro
  simp [Mask.profile, Option.forall, W, Mask.clause]

lemma mask_neg : t.mask.profile 0 < 0 := by simpa using t.f_neg

end Tent

namespace Sensors

variable {R L : Type} (S : Sensors R L)

abbrev masks (i : S.I) : Mask := (S.tent i).mask

lemma neg (i : S.I) : (S.masks i).profile 0 < 0 :=
  (S.tent i).mask_neg

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
