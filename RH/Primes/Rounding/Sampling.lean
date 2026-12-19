module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Primes.Rounding.Mesh
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Estimate the contribution of the cell that contains a prime after translation.
The bounds hold for every station and every probability distribution obtained
by sampling a smooth weight on one orbit of the grid.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Finset Real

variable {ι : Type*} {B R : ℝ} {N : ℕ}

public theorem sum_ite_le_unique {I : Finset ι} {p : ι → Prop} [DecidablePred p]
    {f : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ I, p i → f i ≤ M)
    (hu : ∀ i ∈ I, p i → ∀ j ∈ I, p j → i = j) :
    (∑ i ∈ I, if p i then f i else 0) ≤ M := by
  by_cases h : ∃ i ∈ I, p i
  · obtain ⟨i, hi, hpi⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · simpa [hpi] using hf i hi hpi
    · intro j hj hne
      exact ite_eq_right (fun hpj ↦ hne (hu _ hj hpj _ hi hpi))
  · push Not at h
    rw [sum_eq_zero (fun i hi ↦ ite_eq_right (h i hi))]
    exact hM

/-! ## Periods available in the outer window -/

@[expose] public def periods (B R : ℝ) : Finset ℤ :=
  Icc ⌈-R / B⌉ ⌊(R - B) / B⌋

private theorem mem_periods (hB : 0 < B) (k : ℤ) :
    k ∈ periods B R ↔ -R ≤ k * B ∧ k * B + B ≤ R := by
  rw [periods, mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hB, le_div_iff₀ hB,
    le_sub_iff_add_le]

private theorem zero_mem_periods (hB : 0 < B) (hR : 4 * B ≤ R) : 0 ∈ periods B R := by
  rw [mem_periods hB]
  push_cast
  constructor <;> linarith

private theorem card_periods (hB : 0 < B) (hR : 4 * B ≤ R) :
    ((periods B R).card : ℝ) ≤ 2 * R / B := by
  have hlo := (mem_Icc.mp (zero_mem_periods hB hR))
  have h := congrArg (fun v : ℤ ↦ (v : ℝ)) (Int.card_Icc_of_le _ _ (show
    ⌈-R / B⌉ ≤ ⌊(R - B) / B⌋ + 1 by omega))
  push_cast at h
  rw [periods, h]
  have : (R - B) / B = R / B - 1 := by rw [sub_div, div_self hB.ne']
  calc
    _ ≤ (R - B) / B + 1 - -R / B :=
      sub_le_sub (add_le_add_left (Int.floor_le _) _) (Int.le_ceil _)
    _ = _ := by rw [this]; ring

namespace Mesh

/-! ## Expected score estimate -/

/-- Score in one lifted cell at trim `r` and shift `t`. -/
@[expose] public def score (g : Mesh B N) (P : Finset ι) (x w : ι → ℝ) (r : ℝ)
    (i : Fin N) (k : ℤ) (t : ℝ) : ℝ :=
  ∑ p ∈ P, if g.left i k + r ≤ x p + t ∧ x p + t ≤ g.right i k - r then w p else 0

-- Pointwise expected inclusion score, before multiplying by the sample weight
private def inclusion (g : Mesh B N) (W : ℝ → ℝ) (R r y : ℝ) : ℝ :=
  ∑ i, ∑ k ∈ periods B R,
    if g.left i k + r ≤ y ∧ y ≤ g.right i k - r then W (g.left i k) else 0

private def boundaryCharge (g : Mesh B N) (R r y : ℝ) : ℝ :=
  ∑ k ∈ periods B R, if ∃ i, |y - g.left i k| ≤ r then 1 else 0

variable {P : Finset ι} {x w : ι → ℝ} {W : ℝ → ℝ} {δ M : ℝ}

private theorem inclusion_bound (g : Mesh B N) (hR : 4 * B ≤ R)
    (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + 2 * |a - b|) (r y : ℝ) :
    (if |y| ≤ R / 2 then W y else 0) ≤
      g.inclusion W R r y + (g.boundaryCharge R r y + 4 * (B / N)) := by
  have hB := g.period_pos
  have hw : 0 ≤ 4 * (B / N) := by positivity
  have hrow (i : Fin N) :
      0 ≤ ∑ k ∈ periods B R,
        if g.left i k + r ≤ y ∧ y ≤ g.right i k - r then W (g.left i k) else 0 :=
    sum_nonneg fun _ _ ↦ by split <;> [apply hW; exact le_rfl]
  have hi : 0 ≤ g.inclusion W R r y := sum_nonneg fun i _ ↦ hrow i
  have hc : 0 ≤ g.boundaryCharge R r y := sum_nonneg fun _ _ ↦ by split <;> norm_num
  by_cases hy : |y| ≤ R / 2
  swap
  · rw [ite_eq_right hy]
    exact add_nonneg hi (add_nonneg hc hw)
  rw [ite_eq_left hy]
  obtain ⟨i, k, hl, hr⟩ := g.cover y
  have hk : k ∈ periods B R := by
    rw [mem_periods hB]
    obtain ⟨hu, hv⟩ := abs_le.mp hy
    obtain ⟨hl', hr'⟩ := g.bounds i k
    constructor <;> linarith
  by_cases h : g.left i k + r ≤ y ∧ y ≤ g.right i k - r
  · have hcost : W (g.left i k) ≤ g.inclusion W R r y := by
      apply le_trans _ (single_le_sum (fun i _ ↦ hrow i) (mem_univ i))
      rw [← ite_eq_left h (t := W (g.left i k)) (e := 0)]
      exact single_le_sum (f := fun l : ℤ ↦
        if g.left i l + r ≤ y ∧ y ≤ g.right i l - r then W (g.left i l) else 0)
        (fun _ _ ↦ by split <;> [apply hW; exact le_rfl]) hk
    have hvalue := hlip y (g.left i k)
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hvalue
    linarith [(g.length i k).2]
  · obtain ⟨l, hlk, hl'⟩ : ∃ l ∈ periods B R, ∃ j, |y - g.left j l| ≤ r := by
      by_cases h' : g.left i k + r ≤ y
      · have : g.right i k - r < y := not_le.mp fun hn ↦ h ⟨h', hn⟩
        obtain ⟨j, l, hl', he⟩ := g.right_eq_left i k
        refine ⟨l, ?_, j, by rw [← he, abs_le]; constructor <;> linarith⟩
        rcases hl' with rfl | rfl
        · exact hk
        · rw [mem_periods hB]
          push_cast
          obtain ⟨hu, hv⟩ := abs_le.mp hy
          obtain ⟨hl'', hr''⟩ := g.bounds i k
          constructor <;> linarith
      · exact ⟨k, hk, i, by rw [abs_le]; constructor <;> linarith⟩
    have : 1 ≤ g.boundaryCharge R r y := by
      have := single_le_sum
        (f := fun l : ℤ ↦ if ∃ j, |y - g.left j l| ≤ r then (1 : ℝ) else 0)
        (fun _ _ ↦ by split <;> norm_num) hlk
      rwa [ite_eq_left hl'] at this
    linarith [hW' y]

private theorem expected_bound (g : Mesh B N) (hδ : 0 < δ) (hR : 4 * B ≤ R)
    (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + 2 * |a - b|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hdisp : g.Disperses P x δ) (t : ℝ) :
    (∑ p ∈ P, w p * if |x p + t| ≤ R / 2 then W (x p + t) else 0) ≤
      (∑ i, ∑ k ∈ periods B R, W (g.left i k) * g.score P x w δ i k t)
        + (2 * R / B * M + P.card * (M * (4 * (B / N)))) := by
  have hB := g.period_pos
  -- Sum of pointwise inclusion terms equals expected score.
  have hexp : (∑ p ∈ P, w p * g.inclusion W R δ (x p + t)) =
      (∑ i, ∑ k ∈ periods B R, W (g.left i k) * g.score P x w δ i k t) := by
    simp only [inclusion, score, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun p _ ↦ ?_
    split <;> ring
  -- Each period charged a boundary loss at most M.
  have hbdry : (∑ p ∈ P, w p * g.boundaryCharge R δ (x p + t)) ≤ 2 * R / B * M := by
    simp only [boundaryCharge, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (card_periods hB hR) hM)
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro k _
    refine sum_ite_le_unique hM (fun p hp _ ↦ (hw p hp).2) ?_
    rintro p hp ⟨i, hi⟩ q hq ⟨j, hj⟩
    exact hdisp t k p hp q hq i j (by linarith only [hi,hδ]) (by linarith only [hj,hδ])
  calc
    _ ≤ ∑ p ∈ P, w p * (g.inclusion W R δ (x p + t) +
        (g.boundaryCharge R δ (x p + t) + 4 * (B / N))) :=
      sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
        (g.inclusion_bound hR hW hW' hlip _ _) (hw p hp).1
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, hexp]
      refine add_le_add le_rfl (add_le_add hbdry ?_)
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p hp ↦
        mul_le_mul_of_nonneg_right (hw p hp).2 (by positivity)

/-! ## Rounding on the prescribed stations -/

private theorem bounded_score (g : Mesh B N)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (B / N) < |x p - x q|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin N) (k : ℤ) (t : ℝ) :
    g.score P x w r i k t ∈ Set.Icc 0 M := by
  constructor
  · exact sum_nonneg fun p hp ↦ by split <;> [exact (hw p hp).1; exact le_rfl]
  refine sum_ite_le_unique hM (fun p hp _ ↦ (hw p hp).2) ?_
  rintro p hp ⟨hp₁, hp₂⟩ q hq ⟨hq₁, hq₂⟩
  by_contra h
  apply (hspace p hp q hq h).not_ge
  rw [abs_le]
  constructor <;> linarith [(g.length i k).2]

end Mesh
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
