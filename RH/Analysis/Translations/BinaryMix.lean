import RH.Analysis.Translations.BinaryMixMarks
import RH.Analysis.Translations.BinaryMixRound
import RH.Analysis.Translations.BinaryMixSample

/-! Choose a single vector for a weight profile before testing any translation.
Every exceptional translation for the weighted sum then fails the same test. -/
noncomputable section
open Finset Filter Real MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Disk.Binary.Mix

/-- The same vector works for all translations and for every subwindow. -/
theorem common_choice {J t : ℕ} (ht : 0 < t)
    (hb : 2 < b t) (hlog : log (U J t) ≤ b t)
    (A : ℝ → ℝ) (antiA : Antitone A) (rangeA : ∀ y, A y ∈ Set.Icc (0:ℝ) 1) :
    let W := fun y => A y - A (y + log 2)
    ∃ e : Fin (C J t) → ℤ, (∀ i, -(t:ℤ) ≤ e i ∧ e i < t) ∧
    ∀ u ∈ Set.Icc (-log (b t)) (log (b t)), ∀ R : ℝ → Prop, ∀ [DecidablePred R],
    (∀ y, R y → -log (b t) < y ∧ y ≤ log (b t)) →
    (∑' p : Nat.Primes, dLog p * (if R (log p.val - T J t + u) then
      W (log p.val - T J t + u) else 0)) ≤ (∑ i, cell J t i (e i) u) + 1/(m J t:ℝ) := by
  intro W
  let : Nonempty (Fin (C J t)) := ⟨⟨0,C_pos ..⟩⟩
  let : Nonempty (Shifts t) := ⟨⟨0,mem_Ico.mpr (by omega)⟩⟩
  let w (i : Fin (C J t)) (j : Shifts t) := W (left J t i j)
  let g (i : Fin (C J t)) (j : Shifts t) := cell J t i j.val
  have hn (x : ℝ) : 0 ≤ W x :=
    sub_nonneg.mpr (antiA (le_add_of_nonneg_right (log_nonneg (by norm_num))))
  have prob (x : ℝ) (_ : x ∈ Set.Icc 0 (log 2)) :
      ∑ j ∈ Finset.Ico (-(t:ℤ)) t, W (x+j*log 2) ≤ 1 :=
    subprob A antiA rangeA x (log_nonneg (by norm_num)) _
  have hw : ∀ i j, 0 ≤ w i j := fun i j => hn _
  have pos : 0 < rate J t := by unfold rate; have := m_pos J t; positivity
  obtain ⟨E,n,upper,cover⟩ := all_marks (J:=J) hb
  have hg (s : ℝ) (h : s ∈ E) (i : Fin (C J t)) (j : Shifts t) :
      g i j s ∈ Set.Icc 0 (M J t) := bounded (by omega) hlog (upper s h) i j
  obtain ⟨small,price,cost⟩ := numerical J hb hlog
  obtain ⟨e,fit⟩ := round_samples E w g hw (left_sum J W prob) hg (by have := X_pos J t; have := b_pos t; unfold M; positivity) pos small
    (by exact_mod_cast n : (E.card:ℝ) ≤ (U J t:ℝ)^3)
  refine ⟨fun i => (e i).val, fun i => mem_Ico.mp (e i).property, ?_⟩
  intro u hu R dec sub
  refine (compare A antiA rangeA R sub hb hlog hu).trans ?_
  obtain ⟨s,h,eq⟩ := cover u hu
  have bound := fit s h
  rw [Fintype.card_fin] at bound
  have deficit := le_of_mul_le_mul_left (bound.trans price) pos
  simp_rw [eq]
  unfold g w at deficit
  rw [show 1/(m J t:ℝ) = 1/(2*m J t) + 1/(2*m J t) by ring]
  linarith only [deficit,cost]

end Disk.Binary.Mix
