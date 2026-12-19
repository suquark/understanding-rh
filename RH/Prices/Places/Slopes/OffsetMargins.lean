module
public import RH.Prices.Places.Slopes.OffsetBook
public import RH.Prices.Places.Slopes.OffsetBorder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The selected prime rows remain unchanged. Both internal uses
of the old margin need only a smaller positive number. Its square
factor cancels the two copies of u+1 in the slopes of the bend. -/
@[expose] public noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain High
open Real
namespace ExactPrice.Offset.SlopeStep
open High.History

def halfMargin (t : Book) (u : ℝ) := (u+1)^2 / (3600 * (cap t:ℝ)^3)
def margin (t : Book) (u : ℝ) := halfMargin t u + halfMargin t u
def calibrated (t : Book) (a : Tent) (d u peak δ : ℝ) :=
  0 < u ∧ height a d u peak (δ/2) = halfMargin t u / (u+1)

variable {t : Book} {b : High.Batch} (r : Radius) {peak : ℝ}
    (good : t.good) (mem : b ∈ t.hist.flatten) (hi : b.scale ≤ peak)

lemma margin_pos (t : Book) (u : ℝ) (hu : 0 < u) : 0 < margin t u := by
  have pos : 0 < (cap t:ℝ) := zero_lt_one.trans_le (cap_pos t)
  unfold margin halfMargin
  positivity

include good mem in
lemma small : halfMargin t (b.right r) ≤ b.left r / 200 := by
  obtain ⟨hs,hi'⟩ := scale_control good mem
  have pos : 0 < (cap t:ℝ) := zero_lt_one.trans_le (cap_pos t)
  have inv : (cap t:ℝ)⁻¹ ≤ b.scale := by
    simpa only [one_div,inv_inv] using
      one_div_le_one_div_of_le (inv_pos.mpr b.scale_pos) hi'
  have upper : b.right r + 1 ≤ 3 * (cap t:ℝ) := by
    linarith only [b.right_le r,hs,cap_pos t]
  have px := b.scale_pos.trans (b.scale_lt_right r)
  calc
    _ ≤ (3 * (cap t:ℝ))^2 / (3600 * (cap t:ℝ)^3) := by unfold halfMargin; gcongr
    _ = (cap t:ℝ)⁻¹/400 := by field_simp; ring
    _ ≤ _ := by linarith only [inv,b.half_scale_le_left r]

include good mem in
lemma margin_le : margin t (b.right r) ≤ b.left r / 100 := by
  unfold margin
  linarith only [small r good mem]

include good mem hi in
lemma window :
    calibrated t (shape r b) (b.left r) (b.right r) peak (margin t (b.right r)) := by
  have room := small r good mem
  have hr := b.scale_pos.trans (b.scale_lt_right r)
  have peak_le : b.left r / 200 ≤ peak / 2 := by linarith only [b.left_lt_scale r,b.scale_pos,hi]
  have bound : halfMargin t (b.right r) ≤ b.right r + 1 := by
    linarith only [room,b.left_lt_scale r,b.scale_pos,b.scale_lt_right r]
  refine ⟨hr,?_⟩
  rw [height,limit,margin,add_self_div_two,
    min_eq_left (room.trans (le_min (left_room r b) (le_min (right_room r b) peak_le)))]
  exact min_eq_left ((div_le_one_of_le₀ bound (by positivity)).trans (tail_room r b))

end ExactPrice.Offset.SlopeStep
end
