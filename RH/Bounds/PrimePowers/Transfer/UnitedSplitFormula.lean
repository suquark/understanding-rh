module
public import RH.Bounds.PrimePowers.Transfer.UnitedSplit
import all RH.Bounds.PrimePowers.Sensors.ProductFormula

/-! The maximum of the perturbed lines changes the read.
Only the last line changes the larger of the two clauses,
and it cancels against the row in the reference profile. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain
open scoped Classical
namespace RampGeo.Split.Good
variable {b : Bend} {c : b.I} {t : Tent} {s d u ρ η x : ℝ} {θ : b.I → ℝ}
    (h : Good t b c s d u ρ η θ)

/-- Keep a single correction on both the increasing and decreasing
clauses. It cancels in every comparison of their intercepts. -/
def single (h : Good t b c s d u ρ η θ) (k : b.I) : Tent where
  I := t.I
  J := t.J
  head i := lift b θ (t.head i) k
  row := lift b θ t.row k
  side j := lift b θ (t.side j) k
  head_pos i := h.below i k
  row_neg := h.above none k
  side_neg j := h.above (some j) k
  head_neg i := (add_lt_add_right (h.valid.intercept_mem k).2 _).trans_le (h.head i)
  head_lt i := add_lt_add_left (t.head_lt i) _
  side_lt j := add_lt_add_left (t.side_lt j) _

lemma single_eq (k : b.I) (x : ℝ) :
    (h.single k).W x = t.W x + b.piece θ k x := by
  have hf : (h.single k).f x = t.f x + b.piece θ k x := by
    apply le_antisymm
    · apply (h.single k).f_le.mpr
      intro i
      change lift b θ (t.head i) k x ≤ _
      rw [lift_apply]
      exact add_le_add (t.head_le x i) le_rfl
    · rw [←le_sub_iff_add_le]
      apply t.f_le.mpr
      intro i
      rw [le_sub_iff_add_le,←lift_apply]
      exact (h.single k).head_le x i
  have hg : (h.single k).g x = t.g x + b.piece θ k x := by
    apply le_antisymm
    · apply (h.single k).g_le.mpr
      constructor
      · change lift b θ t.row k x ≤ _
        rw [lift_apply]
        exact add_le_add (t.row_le x) le_rfl
      · intro j
        change lift b θ (t.side j) k x ≤ _
        rw [lift_apply]
        exact add_le_add (t.side_le x j) le_rfl
    · rw [←le_sub_iff_add_le]
      apply t.g_le.mpr
      constructor
      · rw [le_sub_iff_add_le,←lift_apply]
        exact (h.single k).row_le x
      · intro j
        rw [le_sub_iff_add_le,←lift_apply]
        exact (h.single k).side_le x j
  rw [Tent.W,hf,hg,min_add_add_right,Tent.W]

lemma head_eq : h.tent.f x = t.f x + b.value θ x := by
  apply le_antisymm
  · apply h.tent.f_le.mpr
    rintro ⟨i,j⟩
    change lift b θ (t.head i) j x ≤ _
    rw [lift_apply]
    exact add_le_add (t.head_le x i) (b.piece_le_value θ j x)
  · obtain ⟨j,hj⟩ := b.exists_active θ x
    rw [hj,←le_sub_iff_add_le]
    apply t.f_le.mpr
    intro i
    rw [le_sub_iff_add_le,←lift_apply]
    exact h.tent.head_le x (i,j)

lemma side_eq : h.tent.g x = t.g x + b.piece θ c x := by
  apply le_antisymm
  · apply h.tent.g_le.mpr
    constructor
    · change lift b θ t.row c x ≤ _
      rw [lift_apply]
      exact add_le_add (t.row_le x) le_rfl
    · intro j
      change lift b θ (t.side j) c x ≤ _
      rw [lift_apply]
      exact add_le_add (t.side_le x j) le_rfl
  · rw [←le_sub_iff_add_le]
    apply t.g_le.mpr
    constructor
    · rw [le_sub_iff_add_le,←lift_apply]
      exact h.tent.row_le x
    · intro j
      rw [le_sub_iff_add_le,←lift_apply]
      exact h.tent.side_le x j

include h in
lemma last_value (hx : s ≤ x) : b.value θ x = b.piece θ c x := by
  obtain ⟨i,e⟩ := b.exists_active θ x
  exact le_antisymm (e.trans_le (h.left i (h.final i) hx)) (b.piece_le_value θ c x)

lemma crossing' : h.tent.f s = h.tent.g s := by
  rw [h.head_eq,h.side_eq,h.last_value le_rfl,h.matchAt]

include h in
lemma before_crossing (a : t.f x ≤ t.g x) : x ≤ s := by
  refine le_of_not_gt fun hx => ?_
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => t.head j s)
  have gt : t.f s < t.f x := by
    apply lt_of_lt_of_le _ (t.head_le x i)
    apply (show t.f s = t.head i s from eq).trans_lt
    rw [Line.apply,Line.apply]
    exact add_lt_add_left (mul_lt_mul_of_pos_left hx (t.head_pos i)) _
  exact gt.not_ge (a.trans ((t.g_anti hx.le).trans_eq h.matchAt.symm))

lemma same_side (a : t.f x ≤ t.g x) : h.tent.f x ≤ h.tent.g x := by
  have hx := h.before_crossing a
  exact (h.tent.f_mono hx).trans (h.crossing'.trans_le (h.tent.g_anti hx))

lemma row_before (simple : IsEmpty t.J) : h.tent.g x = h.tent.row x :=
  Tent.row_of_empty h.tent simple x

lemma formula (x : ℝ) : h.tent.W x = t.W x + b.value θ x ∧
    max (h.tent.f x) (h.tent.g x) = max (t.f x) (t.g x) + b.piece θ c x := by
  unfold Tent.W
  rcases le_total x s with hx|hx
  · have orig := (t.f_mono hx).trans (h.matchAt.trans_le (t.g_anti hx))
    have moved := h.same_side orig
    rw [min_eq_left moved,max_eq_right moved,min_eq_left orig,max_eq_right orig]
    exact ⟨h.head_eq,h.side_eq⟩
  · have orig := (t.g_anti hx).trans (h.matchAt.symm.trans_le (t.f_mono hx))
    have moved := (h.tent.g_anti hx).trans (h.crossing'.symm.trans_le (h.tent.f_mono hx))
    rw [min_eq_right moved,max_eq_left moved,min_eq_right orig,max_eq_left orig]
    rw [h.head_eq,h.side_eq,h.last_value hx]
    exact ⟨rfl,rfl⟩

lemma dummy (z : ℝ) : h.tent.mask.dummy z = t.mask.dummy z := by
  have eq : h.tent.mask.dummyProfile = t.mask.dummyProfile := by
    ext P
    rw [Tent.dummy_formula,Tent.dummy_formula,(h.formula (P 0)).2]
    change _ - lift b θ t.row c (P 0) = _
    rw [lift_apply,add_sub_add_right_eq_sub]
  unfold Mask.dummy
  rw [eq]

end RampGeo.Split.Good
end
