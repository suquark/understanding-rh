module
public import RH.Supplement.PrimeOrder.OrderedActual
import all RH.Bounds.Stage.StageHigh
public import RH.Supplement.Places.Slopes.OffsetTemperature
public import RH.Coefficients.Local.KSource

/-! A uniform integer cutoff works for every block and every
geometric position of the walk. No real reciprocal is evaluated. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitSum High
open Certified.RationalRead.LocalBound.FiniteDemand
open High.History Primes ExactPrice.Temperatures
namespace ExactPrice.Offset.PageOrder

variable (book : Book) (q b m A C n : ℕ)

def rate (size age : ℕ) : ℕ :=
  SlopeStep.factor book m (SlopeStep.batchAsk book q b m A n
    (lowWidth b m C) (1/(16000*A)) size age)

def rates : List BlockData → ℕ × ℕ
  | [] => (0,0)
  | s :: ss =>
    let t := rates ss
    (t.1 + 1, max t.2 (rate book q b m A C n s.roots.values.length t.1))

theorem counted (ss : List BlockData) :
    (rates book q b m A C n ss).1 = ss.length := by
  induction ss with
  | nil => rfl
  | cons _ _ ih => simp only [rates,List.length_cons,ih]

def multiplier : ℕ := (rates book q b m A C n (blocks book)).2

def cut (z B : ℕ) := max B (z * multiplier book q b m A C n)

variable (batch : Block) (past : Hist)
    (occurs : List.IsSuffix (batch :: past) book.hist)

include occurs in
theorem controls :
    SlopeStep.factor book m (SlopeStep.batchAsk book q b m A n
      (lowWidth b m C) (1/(16000*A)) batch.length past.length)
    ≤ multiplier book q b m A C n := by
  unfold multiplier
  obtain ⟨a,rows,⟨front,e⟩,rfl,rfl⟩ := Serial.locate book occurs
  rw [← e]
  clear e
  induction front with
  | nil =>
    simp only [List.nil_append,rates,List.length_map,counted,rate,BlockData.batch,Roots.length_block]
    exact le_max_right ..
  | cons s ss ih =>
    simp only [List.cons_append,rates]
    exact ih.trans (le_max_left ..)

include occurs in
theorem sufficient (z B : ℕ) {c : ℝ}
    (hlim : c⁻¹ ≤ (SlopeStep.factor book m (SlopeStep.batchAsk book q b m A n
      (lowWidth b m C) (1/(16000*A)) batch.length past.length) : ℝ))
    {t : ℝ} (ht : 0 < t) (hz : t ≤ z) :
    B ≤ cut book q b m A C n z B ∧ (c / t)⁻¹ ≤ (cut book q b m A C n z B : ℝ) := by
  refine ⟨le_max_left ..,?_⟩
  have lim := hlim.trans (Nat.cast_le.mpr (controls book q b m A C n batch past occurs))
  exact (covers_scale ht lim z hz).trans (Nat.cast_le.mpr (le_max_right ..))

end ExactPrice.Offset.PageOrder
end
