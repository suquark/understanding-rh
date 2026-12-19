module
public import RH.Prices.Places.Slopes.OffsetStride
public import RH.Bounds.PrimePowers.High.Eligible

/-! Compute the number of iterations from integers and the rational
history. The first block has one row per initial radicand. Every later
block installs one center. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain High
namespace ExactPrice.Offset.SlopeStep
open High.History

def columns (t : Book) (b : ℕ) := ceiling t b + 1

lemma enough (t : Book) (b : ℕ) : (pool t b).card ≤ columns t b := by
  erw [pool,Finset.card_subtype]
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

def batchAsk (t : Book) (q b m A n : ℕ) (low high : ℚ) (blocks k : ℕ) : ℚ :=
  ask t A (rowCount low high) (m*q) (columns t b) (blocks*n) k

end ExactPrice.Offset.SlopeStep
end
