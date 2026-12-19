module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Transfer.Cell
public import RH.Coefficients.Masks.Read
public import RH.Geometry.Approximation.Ridge

/-!
# Thin walls

Choose one row per nonempty sign pattern. Along each cut, a tent
is exactly the second difference of three displaced hinges.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Filter Set Topology
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

/-- Exactly one variable for each noncentral cell. -/
abbrev Edge (C : Finset Cut) := {r : Region C // r ≠ central C}

def component (C : Finset Cut) : Option (Edge C) → Region C :=
  fun i => i.elim (central C) Subtype.val

structure WallMask (C : Finset Cut) (H : ℝ) where
  M : Mask
  slot : Edge C ≃ M.Y
  assign : Option M.Y → Region C
  assign_eq (i) : assign (Option.map slot i) = component C i
  wall : Set C → PL
  convex (s) : (wall s).Cvx
  high (s) (P) : wall s P ≤ H → Fits s P
  nonneg {s} (hs : s ≠ ∅) : 0 ≤ wall s
  le_clause (c) : wall (assign c).val ≤ M.clause c
  neg : M.profile 0 < 0

namespace WallMask

variable {C : Finset Cut}

open scoped Classical in
/-- Positive on the wrong side. -/
private def residual (s : Set C) (c : C) : PL :=
  let q := (Pair.mk c.val.u (-c.val.b)).pl
  if c ∈ s then -q else q

variable [Nonempty C] {s : Set C}

/-- Max violation; negative in the desired strict cell. -/
private def violation (s : Set C) : PL := finSup (residual s)

private lemma violation_convex (s : Set C) : (violation s).Cvx := by
  refine finSup_induction (fun _ _ => PL.Cvx.sup) (fun c => ?_)
  dsimp only [residual]
  split
  · rw [← Pair.pl_neg]
    exact Pair.cvx _
  · exact Pair.cvx _

private lemma fits_of_neg {P : Plane} (h : violation s P < 0) :
    Fits s P := by
  intro c
  have hr : residual s c P < 0 := lt_of_le_of_lt (le_finSup (residual s) c P) h
  dsimp only [residual] at hr
  split_ifs at hr ⊢ <;> simp only [PL.neg_apply, Pair.pl_apply, Pair.mk_apply] at hr <;> linarith

private def steep (H : ℝ) (n : ℕ) (s : Set C) : PL :=
  (n : ℝ) • violation s + PL.const (H + 1)

open scoped Classical in
private def target (H : ℝ) (n : ℕ) (s : Set C) : PL :=
  if s = ∅ then steep H n s else steep H n s ⊔ 0

variable {H : ℝ} {n : ℕ}

private lemma target_convex : (target H n s).Cvx := by
  have h : (steep H n s).Cvx :=
    ((violation_convex s).smul (by positivity)).add (PL.cvx_const _)
  unfold target
  split
  · exact h
  · exact h.sup PL.cvx_zero

private lemma target_high {P : Plane} (h : target H n s P ≤ H) :
    Fits s P := by
  have le : steep H n s ≤ target H n s := by
    unfold target
    split
    · exact le_rfl
    · exact le_sup_left
  have hb := (le P).trans h
  rw [steep, PL.add_apply, PL.const_apply, PL.smul_apply] at hb
  apply fits_of_neg
  by_contra! hn
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hn]

/- Each necessary affine inequality is written down once. -/
open scoped Classical in
private def face (H : ℝ) (n : ℕ) (s : Set C) (c : C) : Pair :=
  let v : Pair := ⟨c.val.u, -c.val.b⟩
  (n : ℝ) • (if c ∈ s then -v else v) + Pair.mk 0 (H + 1)

omit [Nonempty C] in
private lemma face_apply (H : ℝ) (n : ℕ) (s : Set C) (c : C) (x : Plane) :
    face H n s c x = n * residual s c x + (H + 1) := by
  simp only [face,residual]
  split <;> simp
  ring

private lemma face_sup (H : ℝ) (n : ℕ) (s : Set C) (x : Plane) :
    ∃ c : C, face H n s c x = steep H n s x := by
  obtain ⟨c,hc⟩ := exists_eq_finSup (fun c => residual s c x)
  refine ⟨c, ?_⟩
  rw [face_apply, hc, steep, violation, PL.add_apply, PL.smul_apply, PL.finSup_apply]
  rfl

private lemma face_le (H : ℝ) (n : ℕ) (s : Set C) (c : C) (x : Plane) :
    face H n s c x ≤ steep H n s x := by
  rw [face_apply]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (le_finSup (residual s) c x)
    (Nat.cast_nonneg _)) _

omit [Nonempty C] in
private lemma face_head {n : ℕ} (large : ∀ c : C, 2 * (H+2) ≤ n * c.val.b)
    (hH : 0 < H) (c : C) : (face H n ∅ c).b < 0 := by
  have h := face_apply H n (∅ : Set C) c 0
  simp [residual] at h
  linarith [large c]

private lemma one_per_cell (hH : 0 < H) (large : ∀ c : C, 2 * (H+2) ≤ n * c.val.b) :
    ∃ W : WallMask C H, Fintype.card W.M.Y = Fintype.card (Region C) - 1 ∧
      (∀ x, W.M.profile x ≤ max (steep H n (sign C x) x + 1) 0) := by
  classical
  let Y := {r : Region C // r ≠ central C}
  let F : Y → Option C → Pair := fun y j => j.elim 0 (face H n y.val.val)
  choose best _ dom using fun y : Y =>
    Finset.univ.exists_max_image (fun j => (F y j).b) Finset.univ_nonempty
  let row (y : Y) := F y (best y) + Pair.mk 0 1
  have top (y : Y) (j : Option C) : (F y j).b < (row y).b := by
    simp only [row,Pair.add_b]
    exact lt_add_of_le_of_pos (dom y j (Finset.mem_univ _)) one_pos
  let M : Mask := {
    Y := Y
    I := C
    J := fun _ => Option C
    row := row
    head := face H n ∅
    side := F
    head_lt := fun c y => (face_head large hH c).trans (by simpa [F] using top y none)
    side_lt := top }
  let label : Option Y → Region C := fun i => i.elim (central C) Subtype.val
  have low (i : Option Y) : target H n (label i).val ≤ M.clause i := by
    intro x
    obtain ⟨c,hc⟩ := face_sup H n (label i).val x
    cases i with
    | none =>
      change _ ≤ M.headProfile x
      have hc' : (label none).val = ∅ := rfl
      rw [target, ite_eq_left hc', ← hc]
      exact M.head_le c x
    | some y =>
      change _ ≤ M.sideProfile y x
      rw [target, ite_eq_right (show (label (some y)).val ≠ ∅ from fun h => y.prop (Subtype.ext h)), PL.sup_apply, PL.zero_apply, ← hc]
      exact max_le (M.side_le y (some c) x) (by simpa [M,F] using M.side_le y none x)
  have neg : M.profile 0 < 0 := by
    rw [Mask.profile_zero, Mask.headProfile, PL.finSup_apply, finSup_lt_iff]
    intro c
    simpa using (show (M.head c).b < 0 from face_head large hH c)
  refine ⟨⟨M,Equiv.refl _,label,by intro i; cases i <;> rfl,target H n,fun _ => target_convex,fun _ _ => target_high,
    fun {s} hs => by rw [target,ite_eq_right hs]; exact le_sup_right,low,neg⟩, ?_, ?_⟩
  · change Fintype.card Y = _
    have h := Fintype.card_subtype_compl (fun r : Region C => r = central C)
    simp only [Fintype.card_subtype_eq] at h
    exact h
  intro x
  let s := sign C x
  change _ ≤ max (steep H n s x + 1) 0
  by_cases hs : s = ∅
  · rw [hs]
    apply (M.profile_le_head x).trans
    rw [Mask.headProfile, PL.finSup_apply]
    exact finSup_le fun c => (face_le H n ∅ c x).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_left ..))
  · let y : Y := ⟨⟨s,x,rfl⟩,fun h => hs (congrArg Subtype.val h)⟩
    have side (j : Option C) : F y j x ≤ max (steep H n s x) 0 := by
      cases j with
      | none => simp [F]
      | some c => exact (face_le H n s c x).trans (le_max_left ..)
    apply (M.profile_le_side y x).trans
    rw [Mask.sideProfile,PL.finSup_apply]
    apply finSup_le
    rintro (_ | i)
    · change (F y (best y) + Pair.mk 0 1) x ≤ _
      have hbest : best y ≠ none := by
        obtain ⟨c,hc⟩ := Set.nonempty_iff_ne_empty.mpr hs
        have h := dom y (some c) (Finset.mem_univ _)
        intro h0
        rw [h0] at h
        have h' : 0 < (face H n s c).b := by
          simp [face,hc]
          have := c.val.pos
          positivity
        exact h'.not_ge (by simpa [F,y] using h)
      obtain ⟨c,hc⟩ := Option.ne_none_iff_exists.mp hbest
      rw [← hc]
      simp only [Pair.add_apply, Pair.mk_apply, inner_zero_left, zero_add]
      exact (add_le_add_left (face_le H n s c x) _).trans (le_max_left ..)
    · exact (side i).trans (max_le_max_right _ (le_add_of_nonneg_right zero_le_one))

/-- The estimate holds pointwise even at intersections of the cuts. -/
private lemma ridge_bound (hH : 0 < H) (hn : 0 < (n : ℝ)) (W : WallMask C H)
    (bound : ∀ x, W.M.profile x ≤ max (steep H n (sign C x) x + 1) 0) :
    W.M.profile⁺ ≤ ∑ c : C, ridge c.val.u c.val.b ((H+2)/n) n := by
  intro x
  rw [PL.sum_apply]
  have hr : 0 < (H+2)/n := by positivity
  have sn (c : C) : 0 ≤ ridge c.val.u c.val.b ((H+2)/n) n x := by
    rw [ridge_eval _ _ hr hn]
    exact le_max_right ..
  have sum := Finset.sum_nonneg (s := Finset.univ) (fun c _ => sn c)
  refine max_le ?_ sum
  obtain ⟨c,hc⟩ := exists_eq_finSup (fun c => residual (sign C x) c x)
  have eq : violation (sign C x) x = - |⟪c.val.u,x⟫ - c.val.b| := by
    rw [violation, PL.finSup_apply, ← hc]
    by_cases h : c.val.b < ⟪c.val.u,x⟫
    · rw [abs_of_pos (sub_pos.mpr h)]
      simp [residual,sign,h]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp h))]
      simp [residual,sign,h]
      ring
  have hm : W.M.profile x ≤ max ((H+2) - n * |⟪c.val.u,x⟫ - c.val.b|) 0 := by
    apply (bound x).trans
    apply max_le_max_right
    change n * violation (sign C x) x + (H+1) + 1 ≤ _
    rw [eq]
    exact le_of_eq (by ring)
  refine hm.trans (le_trans ?_ (Finset.single_le_sum (fun i _ => sn i) (Finset.mem_univ c)))
  rw [ridge_eval _ _ hr hn,mul_div_cancel₀ _ hn.ne']

private def total (C : Finset Cut) (K : ℝ) : ℝ :=
  ∑ c : C, 4*K*‖c.val.u‖/c.val.b^2

private def slope (C : Finset Cut) (K ε : ℝ) : ℕ :=
  ⌈(∑ c : C, 2*K/c.val.b) + total C K * K / ε⌉₊ + 1

omit [Nonempty C] in
private lemma slope_bounds {K ε : ℝ} (hk : 0 < K) (he : 0 < ε) :
    0 < (slope C K ε : ℝ) ∧ (∀ c : C, 2*K ≤ slope C K ε * c.val.b) ∧
      total C K * (K / slope C K ε) ≤ ε := by
  have h (c : C) : 0 ≤ 2*K/c.val.b := by have := c.val.pos; positivity
  have t : 0 ≤ total C K := Finset.sum_nonneg fun c _ => by positivity
  have hn : 0 < (slope C K ε : ℝ) := by unfold slope; positivity
  have hl : (∑ c : C, 2*K/c.val.b) + total C K * K / ε ≤ slope C K ε := by
    unfold slope
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨hn,fun c => (div_le_iff₀ c.val.pos).mp ?_,?_⟩
  · exact (Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ c)).trans
      ((le_add_of_nonneg_right (by positivity)).trans hl)
  · rw [← mul_div_assoc, div_le_iff₀' hn]
    exact (div_le_iff₀ he).mp ((le_add_of_nonneg_left
      (Finset.sum_nonneg (fun c _ => h c))).trans hl)

/-- The exact number of auxiliary variables, uniform in the requested precision. -/
lemma priced {ε : ℝ} (hH : 0 < H) (hε : 0 < ε) :
    ∃ W : WallMask C H, Fintype.card W.M.Y = Fintype.card (Region C) - 1 ∧
      ∀ t, 0 < t → quote t W.M.profile⁺ ≤ ε := by
  let K := H + 2
  let n := slope C K ε
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨hn,hl,hcost⟩ := slope_bounds (C := C) hk hε
  obtain ⟨W,size,bound⟩ := one_per_cell hH hl
  let r := K / n
  have hr : 0 < r := div_pos hk hn
  refine ⟨W,size,fun t ht => ?_⟩
  have hi (c : C) := paid_ridge c.val.u ht hr hn (b:=c.val.b) (by
    unfold r
    rw [← mul_div_assoc, div_le_iff₀' hn]
    exact hl c) (show (n : ℝ) * r = K from mul_div_cancel₀ _ hn.ne')
  have cost := Paid.sum Finset.univ hi
  rw [← Finset.sum_mul] at cost
  exact (cost.mono (ridge_bound hH hn W bound) hcost).bound hε.le

/-! ### Applying the mask -/

variable {R L X : Type} [CommRing R] {T : Bose R L X}
  (W : WallMask C H) {x : Signal R L X} {j : W.M.Y → X}

omit [Nonempty C]

lemma assign_head : W.assign none = central C := by
  exact W.assign_eq none

open scoped Classical in
open Bose in
lemma resolve (ha : W.M.Applied T j x) (hx : T.Taps x 0) :
    Resolution T H x (fun s => ∑ c with W.assign c = s, W.M.share j x c) := by
  classical
  let u (s : Region C) := ∑ c with W.assign c = s, W.M.share j x c
  have wall (s) : T.Tapped (u s) (W.wall s.val) := by
    refine .sum (W.convex s.val) ?_
    intro c hc
    rw [← (Finset.mem_filter.mp hc).2]
    exact (ha.tappedShare c).mono (W.convex _) (W.le_clause c)
  have sum : ∑ s, u s = x := (Finset.sum_fiberwise ..).trans (W.M.sum_share j x)
  have side (s) (hs : s ≠ central C) : T.Taps (u s) 0 :=
    (wall s).2 _ (by rw [Pair.pl_zero]; exact W.nonneg (fun h => hs (Subtype.ext h)))
  have taps (s) : T.Taps (u s) 0 := by
    rcases ne_or_eq s (central C) with hs | rfl
    · exact side s hs
    · rw [← sum, ← Finset.add_sum_erase _ u (Finset.mem_univ (central C))] at hx
      simpa only [add_sub_cancel_right] using
        hx.sub (.sum (s := Finset.univ.erase (central C)) (z := u)
          (fun s hs => side s (Finset.mem_erase.mp hs).1))
  refine ⟨sum, fun s => ⟨?_, ?_⟩⟩
  · have ht := (taps s).tapped
    rw [Pair.pl_zero] at ht
    exact ⟨_, (wall s).sup ht, le_sup_right,
      fun P hp => W.high s.val P ((le_max_left _ _).trans hp)⟩
  · intro hs l
    rw [Finset.sum_apply, map_sum]
    apply Finset.sum_eq_zero
    rintro (_ | y) hc
    · exact (hs (congrArg Subtype.val (((Finset.mem_filter.mp hc).2).symm.trans W.assign_head))).elim
    · simp [Signal.var]

end WallMask

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
