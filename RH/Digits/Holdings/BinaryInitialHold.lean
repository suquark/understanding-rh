import RH.Digits.Comparison.BinaryInitialWire
import RH.Digits.Splitting.BinaryInitialSplit

/-! The start view holds the word and its permutation on their original cells. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror TensorRate
open PriceDescent.Window Filter Topology Real Certified Certified.Watch
open scoped Classical

namespace UniformDigits.BinaryInitial
variable {n : ℕ} {H : ℝ}

theorem perm_hold :
    (start n H).center.HoldsOn (Cell.hull (controller H)) Prod.snd :=
  View.holdsOn_hull_iff.mpr fun _ hv => .actual fun _ _ h => h.1.2 hv

theorem word_hold :
    (start n H).center.HoldsOn (Cell.hull (wordSites H)) Prod.fst :=
  View.holdsOn_hull_iff.mpr fun _ hv => .actual fun _ _ h => h.1.1 hv

theorem top_hold : (start n H).center.Holds (H • !₂[0,1]) Prod.fst :=
  word_hold _ (Cell.mem_hull (by simp [wordSites,tip]))

end UniformDigits.BinaryInitial
