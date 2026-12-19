module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Width.Axis

public import RH.Coefficients.Masks.Basic

/-!
# Simple masks and coverage

The exchange argument uses simple masks, with each clause a
single affine function. One common head covers the positive part
of a window with a fixed left endpoint and a peak bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange

open OAI.NumberTheory.Transcendence.Tensor

/-- A mask with one affine function per clause. -/
structure SimpleMask where
  Y : Type
  [fintype : Fintype Y]
  head : Pair
  row : Y → Pair
  radius : ℝ
  positive : 0 < radius
  room : ∀ x : Plane, ‖x‖ ≤ radius → ∀ j : Option Y, head x + 1 ≤ (j.elim (0 : Pair) row) x

attribute [instance] SimpleMask.fintype

namespace SimpleMask

variable (F : SimpleMask)

lemma gap (x : Plane) (hx : ‖x‖ ≤ F.radius) (j : Option F.Y) :
    F.head x < (j.elim (0 : Pair) F.row) x := (lt_add_one _).trans_le (F.room x hx j)

lemma head_lt (y) : F.head.b < (F.row y).b := by
  simpa using F.gap 0 (by simpa using F.positive.le) (some y)

lemma neg : F.head.b < 0 := by
  simpa using F.gap 0 (by simpa using F.positive.le) none

/-- The actual mask. -/
abbrev mask : Mask where
  Y := F.Y
  I := Unit
  J := fun _ => Empty
  row := F.row
  head := fun _ => F.head
  side := fun _ => Empty.elim
  head_lt := fun _ => F.head_lt
  side_lt := fun _ j => Empty.elim j

abbrev profile := F.mask.profile

lemma headProfile : F.mask.headProfile = F.head.pl :=
  finSup_const (ι := F.mask.I) F.head.pl

lemma sideProfile (y : F.Y) : F.mask.sideProfile y = (F.row y).pl :=
  le_antisymm
    (finSup_le (by
      rintro (_ | j)
      · exact le_rfl
      · exact Empty.elim j))
    (F.mask.row_le _)

lemma profile_zero : F.profile 0 = F.head.b := by
  rw [profile, Mask.profile_zero, headProfile, Pair.pl_apply, Pair.apply_zero]

lemma le_profile (P : Plane) (r : ℝ) :
    r ≤ F.profile P ↔ r ≤ F.head P ∧ ∀ y, r ≤ F.row y P := by
  rw [profile, Mask.profile, PL.finInf_apply, le_finInf_iff, Option.forall]
  change (r ≤ F.mask.headProfile P ∧ ∀ y, r ≤ F.mask.sideProfile y P) ↔ _
  simp [headProfile, sideProfile]

/-! ### Exact coverage -/

/-- Indices record occurrences. Repeated real affine functions need no equality test. -/
structure Rows where
  I : Type
  J : I → Type
  [rows : Fintype I]
  [entry : ∀ i, Fintype (J i)]
  [nonempty : Nonempty I]
  [has : ∀ i, Nonempty (J i)]
  line : ∀ i, J i → Pair

attribute [instance] Rows.rows Rows.entry Rows.nonempty Rows.has

namespace Rows

def Holds (s : Rows) (f : PL) : Prop :=
  ∀ (P : Plane) (r : ℝ), r ≤ f P ↔ ∃ i, ∀ j, r ≤ s.line i j P

def join (s t : Rows) : Rows where
  I := s.I ⊕ t.I
  J := Sum.elim s.J t.J
  entry := by rintro (i|i) <;> simp <;> infer_instance
  has := by rintro (i|i) <;> simp <;> infer_instance
  line := fun i => match i with
    | .inl i => s.line i
    | .inr i => t.line i

def meet (s t : Rows) : Rows where
  I := s.I × t.I
  J i := s.J i.1 ⊕ t.J i.2
  line i := Sum.elim (s.line i.1) (t.line i.2)

/-- A rational lower enclosure at each occurrence suffices. One may take the
first index minimizing its rational lower endpoint. -/
lemma pivots (s : Rows) {δ : ℝ}
    (q : ∀ i, s.J i → ℚ)
    (bounds : ∀ i j, (q i j : ℝ) ≤ (s.line i j).b ∧ (s.line i j).b ≤ q i j + δ) :
    ∃ (p : ∀ i, s.J i) (a : s.I → ℚ),
      (∀ i j, (a i : ℝ) ≤ (s.line i j).b) ∧ ∀ i, (s.line i (p i)).b ≤ a i + δ := by
  choose p _ best using fun i => Finset.univ.exists_min_image (q i) Finset.univ_nonempty
  refine ⟨p,fun i => q i (p i),fun i j => ?_,fun i => (bounds i _).2⟩
  exact (Rat.cast_le.mpr (best i j (Finset.mem_univ j))).trans (bounds i j).1

lemma lower (s : Rows) {δ : ℝ} (hd : 0 < δ) :
    ∃ (p : ∀ i, s.J i) (a : s.I → ℚ),
      (∀ i j, (a i : ℝ) ≤ (s.line i j).b) ∧ ∀ i, (s.line i (p i)).b ≤ a i + δ := by
  choose q lo hi using fun i j => exists_rat_btwn
    (sub_lt_self (s.line i j).b hd)
  exact s.pivots q fun i j => ⟨(hi i j).le,by linarith only [lo i j]⟩

end Rows

/-- Max concatenates the row families. Min takes one row of each family and
concatenates the two lists of tests. -/
lemma tests (f : PL) : ∃ s : Rows, s.Holds f := by
  induction f using PL.induction with
  | pair p =>
    exact ⟨{ I := Unit, J := fun _ => Unit, line := fun _ _ => p }, by simp [Rows.Holds]⟩
  | sup f g hf hg =>
    obtain ⟨s,hs⟩ := hf
    obtain ⟨t,ht⟩ := hg
    refine ⟨s.join t,fun P r => ?_⟩
    rw [PL.sup_apply,le_max_iff,hs,ht]
    constructor
    · rintro (⟨i,h⟩|⟨i,h⟩)
      · exact ⟨.inl i,h⟩
      · exact ⟨.inr i,h⟩
    · rintro ⟨i,h⟩
      cases i with
      | inl i => exact .inl ⟨i,h⟩
      | inr i => exact .inr ⟨i,h⟩
  | inf f g hf hg =>
    obtain ⟨s,hs⟩ := hf
    obtain ⟨t,ht⟩ := hg
    refine ⟨s.meet t,fun P r => ?_⟩
    rw [PL.inf_apply,le_min_iff,hs,ht]
    constructor
    · rintro ⟨⟨i,x⟩,⟨j,y⟩⟩
      exact ⟨(i,j),by rintro (k|k); exact x k; exact y k⟩
    · rintro ⟨⟨i,j⟩,h⟩
      exact ⟨⟨i,fun k => h (.inl k)⟩,⟨j,fun k => h (.inr k)⟩⟩

/-- One common head on every row. At x = d its value is |P|,
and on the ball of radius d/2 it stays below every side and zero. -/
lemma from_box {f q : PL} {d P : ℝ} (hd : 0 < d)
    (box : ∀ X, 0 < f X → d < X 0 ∧ f X ≤ P) (s : Rows) (hs : s.Holds q) :
    ∃ F : s.I → SimpleMask,
      (∀ i, (F i).radius = d/2) ∧ (∀ i, (F i).profile ≤ q) ∧
        ∀ X, 0 < f X → f X ≤ q X → ∃ i, f X ≤ (F i).profile X := by
  let weight (a : Pair) := ‖a.site‖*(d/2)+|a.b|
  have : Nonempty (Σ i, s.J i) := by
    obtain ⟨i⟩ := s.nonempty
    obtain ⟨j⟩ := s.has i
    exact ⟨⟨i,j⟩⟩
  let C := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Σ i, s.J i => weight (s.line i.1 i.2))
  have sup (i : s.I) (j : s.J i) : weight (s.line i j) ≤ C :=
    Finset.le_sup' (fun k : Σ i, s.J i => weight (s.line k.1 k.2))
      (Finset.mem_univ (⟨i,j⟩ : Σ i, s.J i))
  let B := |C|+1
  let M := (2*(B+|P|))/d
  let h : Pair := ⟨M • axis,-(2*B+|P|)⟩
  have hM : 0 < M := by unfold M B; positivity
  have hm : M*d = 2*(B+|P|) := div_mul_cancel₀ _ hd.ne'
  let F (i : s.I) : SimpleMask := {
    Y := s.J i
    head := h
    row := s.line i
    radius := d/2
    positive := half_pos hd
    room := by
      intro x hx j
      let a : Pair := j.elim 0 (s.line i)
      have hc : weight a + 1 ≤ B := by
        cases j with
        | none => simp [a,weight,B]
        | some j =>
          exact add_le_add_left ((sup i j).trans (le_abs_self C)) _
      have ax : x 0 ≤ d/2 := by
        simpa using (real_inner_le_norm axis x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg axis))
      change h x + 1 ≤ a x
      unfold weight at hc
      unfold h
      rw [Pair.mk_apply, real_inner_smul_left,axis_inner,Pair.apply_def]
      have ha := real_inner_le_norm (-a.site) x
      rw [inner_neg_left, norm_neg] at ha
      linarith only [mul_le_mul_of_nonneg_left ax hM.le,hm,ha,
        mul_le_mul_of_nonneg_left hx (norm_nonneg a.site),neg_le_abs a.b,hc]
  }
  refine ⟨F,fun _ => rfl,fun i X => (hs X _).mpr ⟨i,((F i).le_profile X _).mp le_rfl |>.2⟩,?_⟩
  intro X hX hq
  obtain ⟨i,hi⟩ := (hs X _).mp hq
  obtain ⟨hx,hp⟩ := box X hX
  refine ⟨i,((F i).le_profile X _).mpr ⟨?_,hi⟩⟩
  change f X ≤ h X
  simp only [h, Pair.mk_apply, real_inner_smul_left, axis_inner]
  linarith only [hp, le_abs_self P,hm,mul_le_mul_of_nonneg_left hx.le hM.le]

end SimpleMask
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
