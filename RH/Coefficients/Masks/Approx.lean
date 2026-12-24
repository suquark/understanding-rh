module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Masks.Basic

/-!
# Perturbation into masks

A mask approximates any finite nonempty minimum of PL profiles from
strictly below, with each clause itself dominating its assigned target (minus
the same error). This controls which profile belongs to each share,
needed for splitting using a mask.
-/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

variable {ι : Type} [Finite ι] [Nonempty ι] {ε : ℝ}

noncomputable section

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

end

private lemma lower_tap (s : Rows) {g : PL} (test : s.Holds (-g)) (r : s.I) (x : Plane) :
    ∃ j, s.line r j x ≤ -g x := by
  obtain ⟨v,_,hv⟩ := Finset.univ.exists_min_image (fun j => s.line r j x) Finset.univ_nonempty
  exact ⟨v,(test x _).mpr ⟨r,fun w => hv w (Finset.mem_univ _)⟩⟩

/-- All choices take place at zero. The lower and upper supports use the
same pairs of rows, with the positive profile counted twice or three times. -/
public theorem positive_rows (f : ι → PL) {V : PL} (hV : 0 < V 0) (hn : ∀ x, 0 ≤ V x) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x + 2 * V x ≤ M.clause c x) ∧
      ∀ i x, M.profile x ≤ f i x + 3 * V x := by
  classical
  let := Fintype.ofFinite ι
  choose s test using fun i => tests (-f i)
  obtain ⟨d,cover⟩ := tests (-V)
  have small : 0 < V 0 / 8 := by linarith only [hV]
  choose pick a low near using fun i => (s i).lower small
  obtain ⟨pivot,b,lb,nb⟩ := d.lower small
  have neg (r : d.I) : (b r : ℝ) ≤ -V 0 :=
    (cover 0 _).mpr ⟨r,fun u => by simpa using lb r u⟩
  let A := Σ i, (s i).I × d.I
  have : Nonempty A := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨r⟩ := (s i).nonempty
    obtain ⟨t⟩ := d.nonempty
    exact ⟨⟨i,r,t⟩⟩
  let key : A → ℚ := fun j => a j.1 j.2.1 + 2 * b j.2.2
  obtain ⟨o,_,ho⟩ := Finset.univ.exists_max_image key Finset.univ_nonempty
  let Y := {j : A // j ≠ o}
  let facet (j : A) := (s j.1).J j.2.1 × d.J j.2.2
  let tap (j : A) (u : facet j) :=
    -(s j.1).line j.2.1 u.1 - (2 : ℝ) • d.line j.2.2 u.2
  let row (j : A) :=
    -(s j.1).line j.2.1 (pick j.1 j.2.1) - (3 : ℝ) • d.line j.2.2 (pivot j.2.2)
  have sep {j k : A} (h : key k ≤ key j) (u : facet j) : (tap j u).b < (row k).b := by
    have hh := Rat.cast_le (K := ℝ) |>.mpr h
    dsimp only [key] at hh
    push_cast at hh
    simp only [tap,row,Pair.sub_b,Pair.neg_b,Pair.smul_b,smul_eq_mul]
    linarith only [hh,hV,low j.1 j.2.1 u.1,lb j.2.2 u.2,
      near k.1 k.2.1,nb k.2.2,neg k.2.2]
  let M : Mask := {
    Y := Y
    I := facet o
    J := fun y => facet y.val
    head := tap o
    side := fun y => tap y.val
    row := fun y => row y.val
    head_lt := fun u y => sep (ho y.val (Finset.mem_univ _)) u
    side_lt := fun y u => sep le_rfl u
  }
  let idx : Option Y → A := fun c => c.elim o Subtype.val
  have inc (c : Option Y) (u : facet (idx c)) : (tap (idx c) u).pl ≤ M.clause c := by
    cases c with
    | none => exact M.head_le u
    | some y => exact M.side_le y u
  refine ⟨M,fun c => (idx c).1, ?_, ?_⟩
  · intro c x
    let j := idx c
    obtain ⟨v,hv⟩ := lower_tap (s j.1) (test j.1) j.2.1 x
    obtain ⟨w,hw⟩ := lower_tap d cover j.2.2 x
    apply le_trans _ (inc c (v,w) x)
    change f j.1 x + _ ≤ (tap j (v,w)) x
    simp only [tap,Pair.sub_apply,Pair.neg_apply,Pair.smul_apply]
    linarith only [hv,hw]
  · intro i x
    obtain ⟨r,hr⟩ := (test i x (-f i x)).mp le_rfl
    obtain ⟨t,ht⟩ := (cover x (-V x)).mp le_rfl
    let j : A := ⟨i,r,t⟩
    have hle (u : facet j) : tap j u x ≤ f i x + 3 * V x := by
      change (-(s i).line r u.1 - (2:ℝ) • d.line t u.2) x ≤ _
      simp only [Pair.sub_apply,Pair.neg_apply,Pair.smul_apply]
      linarith only [hr u.1,ht u.2,hn x]
    by_cases h : j = o
    · apply (M.profile_le_head x).trans
      have : Nonempty M.I := M.nonemptyI
      rw [headProfile,PL.finSup_apply]
      apply finSup_le
      change ∀ u : facet o, tap o u x ≤ _
      rw [← h]
      exact hle
    · let y : Y := ⟨j,h⟩
      apply (M.profile_le_side y x).trans
      rw [sideProfile,PL.finSup_apply]
      apply finSup_le
      rintro (_ | u)
      · change (-(s i).line r (pick i r) - (3:ℝ) • d.line t (pivot t)) x ≤ _
        simp only [Pair.sub_apply,Pair.neg_apply,Pair.smul_apply]
        linarith only [hr (pick i r),ht (pivot t)]
      · exact hle u

/-- One mask between D and max D G. Its positive excess over G is exact. -/
public theorem cover_gap {G D : PL} (h : D 0 < G 0) :
    ∃ N : Mask, D ≤ N.profile ∧ D 0 < N.profile 0 ∧ N.profile 0 < G 0 ∧
      (N.profile - G)⁺ = (D - G)⁺ := by
  let V := (1/4:ℝ) • (G-D)⁺
  have hp : 0 < V 0 := mul_pos (by norm_num : (0:ℝ)<1/4)
    (lt_of_lt_of_le (sub_pos.mpr h) (le_max_left _ _))
  have hn : ∀ x, 0 ≤ V x := fun p => mul_nonneg (by norm_num : (0:ℝ)≤1/4) (le_max_right _ _)
  obtain ⟨N,_,lo,hi⟩ := positive_rows (fun _ : Unit => D) hp hn
  have low (p : Plane) : D p + 2 * V p ≤ N.profile p := by
    rw [profile, PL.finInf_apply]
    exact le_finInf fun c => lo c p
  have high (p : Plane) : N.profile p ≤ D p + 3 * ((1/4) * max (G p - D p) 0) :=
    hi () p
  have fit : D ≤ N.profile := fun p => (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (hn p))).trans (low p)
  refine ⟨N,fit,(lt_add_of_pos_right _ (mul_pos (by norm_num) hp)).trans_le (low 0),?_,?_⟩
  · have u := high 0
    rw [max_eq_left (sub_nonneg.mpr h.le)] at u
    linarith
  ext p
  change max (N.profile p - G p) 0 = max (D p - G p) 0
  have u := high p
  rcases le_total (D p) (G p) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)] at u
    rw [max_eq_right (by linarith : N.profile p - G p ≤ 0),
      max_eq_right (sub_nonpos.mpr h)]
  rw [max_eq_right (sub_nonpos.mpr h)] at u
  rw [le_antisymm (by linarith : N.profile p ≤ D p) (fit p)]

/-- Constant error, as needed for reflection probes. -/
public theorem from_rows (f : ι → PL) (hε : 0 < ε) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x - ε ≤ M.clause c x) ∧
      ∀ i x, M.profile x ≤ f i x - ε/2 := by
  obtain ⟨M,π,h₁,h₂⟩ := positive_rows (fun i => f i - PL.const (2 * ε))
    (V := PL.const (ε / 2)) (half_pos hε) (fun _ => (half_pos hε).le)
  refine ⟨M,π,fun c x => ?_,fun i x => ?_⟩
  · have h := h₁ c x
    simp at h
    linarith only [h]
  · have h := h₂ i x
    simp at h
    linarith only [h]

public theorem exists_approx (f : ι → PL) (hε : 0 < ε) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x - ε ≤ M.clause c x) ∧
      ∀ i x, M.profile x < f i x := by
  obtain ⟨M, π, lo, hi⟩ := from_rows f hε
  exact ⟨M, π, lo, fun i x => (hi i x).trans_lt (sub_lt_self _ (half_pos hε))⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
