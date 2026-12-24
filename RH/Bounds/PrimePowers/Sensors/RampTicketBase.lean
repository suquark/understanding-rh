import RH.Bounds.PrimePowers.Sensors.RampBandBase

/-! The scan stops at the peak. No comparison between prime lists from
different points is required, even when they belong to the same lane. -/

noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Disk.Binary Disk.Binary.Sensor Real

namespace RampTicket

abbrev cut (w H : ℕ) : ℝ := RampBand.seed H / 2^(w+6)

theorem cut_pos (w H : ℕ) : 0 < cut w H :=
  div_pos (RampBand.seed_pos H) (by positivity)

open scoped Classical
/-- Use a single rational margin inside the printed subintervals.
It suffices to know that their number is finite and their widths positive. -/
def readRatio (B : Band) : ℝ :=
  1 + (insert (1:ℝ) (Finset.univ.image (β (B:=B)))).min' (Finset.insert_nonempty ..) / 64

theorem readRatio_gt (B : Band) : 1 < readRatio B := by
  let s := insert (1:ℝ) (Finset.univ.image (β (B:=B)))
  have h : 0 < s.min' (Finset.insert_nonempty ..) := by
    have h := s.min'_mem (Finset.insert_nonempty ..)
    rcases Finset.mem_insert.mp h with h|h
    · rw [h];norm_num
    · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
      exact (beta_pos a).trans_eq ha
  exact lt_add_of_pos_right _ (div_pos h (by norm_num))

theorem readRatio_le {B : Band} (a : Piece B) : readRatio B ≤ 1 + β a/64 := by
  apply add_le_add_right
  exact div_le_div_of_nonneg_right (Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))) (by norm_num)

structure Step (J t : ℕ) (core B : Band) (H : ℕ) where
  boost : ℝ → Finset Nat.Primes
  large : ∀ x ∈ Set.Icc (cut (m J t + extra) H) (RampBand.seed H),
    ∀ p ∈ core.primes x, m J t < p.val
  separate : ∀ x ∈ Set.Icc (cut (m J t + extra) H) (RampBand.seed H),
    Disjoint (core.primes x) (boost x)
  mass : ∀ x ∈ Set.Icc (cut (m J t + extra) H) (RampBand.seed H),
    ((↑(m J t+extra:ℕ):ℝ)*log 2)+32 ≤ (m J t:ℝ)*core.weight x dLog + ∑ p ∈ boost x, dLog p
  old_read : ∀ x ∈ Set.Icc (cut (m J t + extra) H) (RampBand.seed H),
    ∀ p ∈ boost x, ∃ a : Piece B, ∀ y > (0:ℝ),
      |log y - log x| ≤ log (readRatio B) → y * p.val ∈ Set.Icc (keepL a) (keepR a)

end RampTicket
end
