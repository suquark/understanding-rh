module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Gain.Window
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import RH.Bounds.PrimePowers.Gain.Bend

/-!
# Perturbing a sensor to allow localized shifts of its profile

Both branches receive the same bend. Consecutive centers sharing an arithmetic row
use a single affine piece. All original centers remain available for local certificates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open Filter Set
open scoped Topology

/-- A positive loss is controlled by one affine piece. Its own grid
point supplies the required local certificate. -/
structure Perturb (t : Tent) (d u peak ρ ε : ℝ) (N : ℕ) where
  tent : (Fin (N+2) → ℝ) → Tent
  region : Set (Fin (N+2) → ℝ)
  radius : ℝ
  positive : 0 < radius
  inside (θ : Fin (N+2) → ℝ) : (∀ i, |θ i| ≤ radius) → θ ∈ region
  anchor {θ} (h : θ ∈ region) (s) (hs : 0 < t.W s) : t.W s ≤ (tent θ).W s
  cut {θ} (h : θ ∈ region) : (tent θ).ValidCut d
  bound {θ} (h : θ ∈ region) (s) : (tent θ).W s ≤ peak
  loss {θ φ} (h : θ ∈ region) (h' : φ ∈ region) (s) :
    ∃ i, (tent θ).W s - (tent φ).W s ≤ θ i - φ i ∧
      (0 < (tent θ).W s → s ∈ Icc d u ∧
        |Real.log s - Real.log (Bend.node d u N i)| ≤ ρ ∧
        (tent θ).W s ≤ t.W s + ε)

variable {t : Tent} {d u peak ρ ε : ℝ} {N : ℕ}

lemma Perturb.shift (P : Perturb t d u peak ρ ε N)
    {θ φ} (h : θ ∈ P.region) (h' : φ ∈ P.region)
    {r : ℝ} (hr : 0 ≤ r) (hshift : ∀ i, φ i = θ i - r) (s) :
    ((P.tent θ).lower r).W s = (P.tent φ).W s := by
  obtain ⟨i, hi, _⟩ := P.loss h h' s
  obtain ⟨j, hj, _⟩ := P.loss h' h s
  rw [Tent.W_lower, max_eq_left hr]
  linarith [hshift i, hshift j]

/-- Build a sensor realizing both branches plus the bend. -/
def realize {η : ℝ} {b : Bend} {θ}
    (h : b.Valid d u ρ η θ)
    (hhead : ∀ i, (t.head i).b + η ≤ 0)
    (htail : ∀ j, (t.branch j).a + η ≤ 0) :
    {t' : Tent // ∀ s,
      t'.f s = t.f s + b.value θ s ∧
      t'.g s = t.g s + b.value θ s ∧
      t'.W s = t.W s + b.value θ s} := by
  classical
  let lift (l : Line) (i : b.I) : Line :=
    ⟨l.a + b.slope i, l.b + (b.intercept i + θ i)⟩
  have heval (l : Line) (i) (s) : lift l i s = l s + b.piece θ i s := by
    simp only [lift, Line.apply, Bend.piece]
    ring
  have neg (j) (i) : (lift (t.branch j) i).a < 0 :=
    (add_lt_add_right (h.slope_mem i).2 _).trans_le (htail j)
  have lt (l : Line) (i) (hl : l.b < t.row.b) : (lift l i).b < (lift t.row b.main).b := by
    apply add_lt_add_of_lt_of_le hl
    rcases eq_or_ne i b.main with rfl | hi
    · exact le_rfl
    · exact (h.top i hi).le
  let t' : Tent := {
    I := t.I × b.I
    J := {j : Option t.J × b.I // j ≠ (none, b.main)}
    head := fun ⟨i, k⟩ => lift (t.head i) k
    row := lift t.row b.main
    side := fun ⟨⟨j, k⟩, _⟩ => lift (t.branch j) k
    head_pos := fun ⟨i, k⟩ => add_pos (t.head_pos i) (h.slope_mem k).1
    row_neg := neg none _
    side_neg := fun ⟨⟨_, _⟩, _⟩ => neg _ _
    head_neg := fun ⟨i, k⟩ =>
      (add_lt_add_right (h.intercept_mem k).2 _).trans_le (hhead i)
    head_lt := fun ⟨i, k⟩ => lt _ k (t.head_lt i)
    side_lt := by
      rintro ⟨⟨j, k⟩, hne⟩
      cases j with
      | none =>
        exact add_lt_add_right (h.top _ (fun he => hne (Prod.ext rfl he))) _
      | some j => exact lt _ k (t.side_lt j)
  }
  refine ⟨t', fun s => ?_⟩
  obtain ⟨k, hk⟩ := b.exists_active θ s
  have upper (l : Line) (j) (v) (hl : l s ≤ v) : lift l j s ≤ v + b.value θ s :=
    (heval _ _ _).trans_le (add_le_add hl (b.piece_le_value _ _ _))
  have hf : t'.f s = _ := le_antisymm
    (t'.f_le.mpr fun ⟨i, _⟩ => upper _ _ _ (t.head_le s i)) (by
      rw [hk, ← le_sub_iff_add_le]
      refine t.f_le.mpr fun i => ?_
      rw [le_sub_iff_add_le, ← heval]
      exact t'.head_le s (i, k))
  have hg : t'.g s = _ := le_antisymm
    (t'.g_le.mpr ⟨upper _ _ _ (t.row_le s), fun ⟨⟨j, k⟩, _⟩ =>
      upper (t.branch j) k _ (Finset.le_sup' (fun j => t.branch j s) (Finset.mem_univ j))⟩)
    (by
      rw [hk, ← le_sub_iff_add_le]
      apply Finset.sup'_le
      intro j _
      rw [le_sub_iff_add_le, ← heval]
      by_cases e : (j, k) = (none, b.main)
      · cases e; exact t'.row_le _
      exact t'.side_le s ⟨(j, k), e⟩)
  exact ⟨hf, hg, by simp [Tent.W, hf, hg, min_add_add_right]⟩

/-- Supply all knob perturbations simultaneously. -/
def grid_perturb (hp : 0 < peak) (hρ : 0 < ρ) (hε : 0 < ε)
    (h : t.Window d u peak) (fine : (u-d)/(N+1:ℝ) < d*ρ/2) :
    Perturb t d u peak ρ ε N := by
  -- The endpoints and the slope of each descending line give a finite list of margins.
  let tail := Finset.univ.inf' Finset.univ_nonempty (fun j : Option t.J => -(t.branch j).a)
  have ht0 : 0 < tail := by
    apply (Finset.lt_inf'_iff _).mpr
    intro j _
    apply neg_pos.mpr
    cases j with
    | none => exact t.row_neg
    | some j => exact t.side_neg j
  let slack := min ε (min (-t.f d) (min (-t.g u) (peak/2)))
  have upper := h.pos.trans h.lt
  have up : 0 < u+1 := by positivity
  have hs : 0 < slack := lt_min hε (lt_min (neg_pos.mpr h.f_neg)
    (lt_min (neg_pos.mpr h.g_neg) (half_pos hp)))
  let η := min (slack / (u+1)) tail
  have hη : 0 < η := lt_min (div_pos hs up) ht0
  have small : η*(u+1) ≤ slack := (le_div_iff₀ up).mp (min_le_left ..)
  have hs₁ : η*(u+1) ≤ ε ∧ η*(u+1) ≤ -t.f d ∧ η*(u+1) ≤ -t.g u ∧ η*(u+1) ≤ peak/2 := by
    simpa only [slack, le_min_iff] using small
  obtain ⟨hsmall,hf,hg,hb⟩ := hs₁
  have hh (i) : (t.head i).b + η ≤ 0 := by
    have h₀ := (t.head_le 0 i).trans (t.f_mono h.pos.le)
    simp only [Line.apply, mul_zero, zero_add] at h₀
    linarith only [hf, h₀, mul_pos hη upper]
  have ht (j) : (t.branch j).a + η ≤ 0 := by
    have hl : η ≤ -(t.branch j).a := (min_le_right _ _).trans
      (Finset.inf'_le _ (Finset.mem_univ j))
    linarith only [hl]
  let b := Bend.grid N d u η
  let R := Bend.room N d u η/16
  have hR := Bend.room_pos N h.pos h.lt hη
  have pos : 0 < R := by unfold R; positivity
  let region : Set (Fin (N+2) → ℝ) := {θ | ∀ i, |θ i| ≤ R}
  -- Extend the formula to all vectors by clipping. On the closed cube nothing changes.
  let clip (θ : Fin (N+2) → ℝ) (i : b.I) := max (-R) (min (θ i) R)
  have valid (θ) : b.Valid d u ρ η (clip θ) := by
    apply Bend.explicit_mesh N h.pos h.lt hρ hη fine
    intro i
    have hclip : |clip θ i| ≤ R := abs_le.mpr
      ⟨le_max_left .., max_le (by linarith only [pos]) (min_le_right ..)⟩
    exact hclip.trans_lt (by unfold R; linarith only [hR])
  let tent θ := (realize (t:=t) (valid θ) hh ht).val
  have same {θ} (hv : θ ∈ region) : clip θ = θ := by
    funext i
    obtain ⟨lo,hi⟩ := abs_le.mp (hv i)
    change max (-R) (min (θ i) R) = θ i
    rw [min_eq_left hi, max_eq_right lo]
  have good {θ} (hv : θ ∈ region) : b.Valid d u ρ η θ := by
    rw [← same hv]
    exact valid θ
  have eq (θ) (hv : θ ∈ region) (s : ℝ) :
      (tent θ).f s = t.f s + b.value θ s ∧
      (tent θ).g s = t.g s + b.value θ s ∧
      (tent θ).W s = t.W s + b.value θ s := by
    simpa only [same hv] using (realize (t:=t) (valid θ) hh ht).property s
  have small' {θ} (hv : θ ∈ region) {s} (hs : s ∈ Icc d u) :
      b.value θ s < η * (u + 1) :=
    (Bend.Valid.value_mem (good hv) (h.pos.le.trans hs.1)).2.trans_le
      (mul_le_mul_of_nonneg_left (by gcongr; exact hs.2) hη.le)
  have cut {θ} (hv : θ ∈ region) : (tent θ).ValidCut d := by
    refine ⟨h.pos, ?_⟩
    rw [(eq θ hv d).1, (eq θ hv d).2.1]
    refine ⟨?_, by gcongr; exact h.f_lt.le⟩
    linarith only [small' hv (left_mem_Icc.mpr h.lt.le), hf]
  have loc {θ} (hv : θ ∈ region) {s} (hs : 0 < (tent θ).W s) : s ∈ Icc d u := by
    constructor
    · by_contra! hlt
      exact hs.not_ge ((cut hv).nonpos hlt.le)
    · have hgu : (tent θ).g u ≤ 0 := by
        rw [(eq θ hv u).2.1]
        linarith only [hg, small' hv (right_mem_Icc.mpr h.lt.le)]
      by_contra! hlt
      exact hs.not_ge ((min_le_right _ _).trans (((tent θ).g_anti hlt.le).trans hgu))
  refine {
    tent := tent
    region := region
    radius := R
    positive := pos
    inside := fun _ hx => hx
    anchor := ?_
    cut := cut
    bound := ?_
    loss := ?_
  }
  · intro θ hv s hs
    have hs' : 0 ≤ s := by
      by_contra! hlt
      exact hs.not_ge ((min_le_left _ _).trans ((t.f_mono hlt.le).trans t.f_neg.le))
    rw [(eq θ hv s).2.2]
    exact le_add_of_nonneg_right (Bend.Valid.value_mem (good hv) hs').1.le
  · intro θ hv s
    rcases le_or_gt ((tent θ).W s) 0 with hs | hs
    · exact hs.trans hp.le
    rw [(eq θ hv s).2.2]
    have : t.W s ≤ peak/2 := h.bound s
    linarith only [this, hb, small' hv (loc hv hs)]
  · intro θ φ hv hv' s
    obtain ⟨i, hi⟩ := b.exists_active θ s
    refine ⟨i, ?_, fun hs => ⟨loc hv hs, Bend.Valid.close (good hv) i (loc hv hs) ?_, ?_⟩⟩
    · rw [(eq θ hv s).2.2, (eq φ hv' s).2.2, add_sub_add_left_eq_sub]
      exact Bend.value_loss (φ := φ) hi
    · rw [← hi]; exact fun j => b.piece_le_value θ j s
    · rw [(eq θ hv s).2.2]
      exact add_le_add_right ((small' hv (loc hv hs)).le.trans hsmall) _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
