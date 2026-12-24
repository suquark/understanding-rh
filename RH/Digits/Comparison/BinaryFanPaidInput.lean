import RH.Digits.Fans.BinaryChoiceInput
import RH.Digits.Comparison.BinaryFanPaidBudget
import RH.Digits.Increments.BinaryPriceGeometry

/-! The first factor and its mask use exactly the same two walls.
The two products use opposite orders of the physical cells. -/
namespace UniformDigits.BinaryFanPaid
open BinaryCompute
open BinaryChoice
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section

variable (v : Params) (n : ℕ)

def plus : View Plane (Seed v n) :=
  BinaryView.seed v n ⊔ View.copy (BinaryView.rightSite v) (fun i => i.2.1)

/-- The original correction still uses the shorter segment. -/
theorem speed_le : Cell.seg (BinaryRead.speed v) ≤ Cell.seg (BinaryView.rightSite v) :=
  BinaryPrice.nested (by positivity) (le_add_of_nonneg_right (by positivity))

theorem total_speed :
    (plus v n).center.Holds (BinaryRead.speed v) (fun i => i.2.1) := by
  have recorded : View.copies {BinaryView.rightSite v} (fun i : Seed v n => i.2.1) ≤
      plus v n := by rw [View.copies_singleton]; exact le_sup_right
  exact BinaryChoice.copied recorded _ (Cell.seg_le.mp (speed_le v))

abbrev geo (b : Bool) (k : Slot v) :=
  let g := BinaryChoice.chosen v b (indices v k).1 (indices v k).2
  { geometry v (if b then g.fan else Order.reverse g.fan)
    (by split; exact g.left; exact neg_le_neg g.right)
    (by split; exact g.right; exact neg_le_neg g.left) with forward := b }

theorem left_subset (b : Bool) (k : Slot v) (S : Finset Plane) :
    (geo v b k).X ⊆ points v S (Seed.firstRank v b k) := by
  cases b
  · have old := input_subset v S _ (y_mid v false (indices v k).2)
    change (tips _ _ (Order.move false (normal (-_))) ∪
      tips _ _ (-Order.move false (normal (-_)))) ⊆ _
    rw [Order.move_false,Order.move_false,neg_neg,neg_neg,neg_neg,Finset.union_comm]
    exact old
  · exact input_subset v S _ (x_mid v true _)

theorem right_subset (b : Bool) (k : Slot v) :
    (geo v b k).Y ⊆ points v (BinaryView.given v) (Seed.lastRank v b k) := by
  cases b
  · have old := input_subset v (BinaryView.given v) _ (x_mid v false (indices v k).1)
    change (tips _ _ (Order.move false (normal (-_))) ∪
      tips _ _ (-Order.move false (normal (-_)))) ⊆ _
    rw [Order.move_false,Order.move_false,neg_neg,neg_neg,neg_neg,Finset.union_comm]
    exact old
  · exact input_subset v _ _ (y_mid v true _)

theorem inputs (b : Bool) (k : Slot v) (l : Fin n) :
    (geo v b k).inputs (fun i : Seed v n => let a := i.start b k l; ⟨a.1,a.2.1,a.2.2.val,[]⟩)
      ≤ BinaryView.seed v n := by
  intro p i j h
  refine ⟨⟨fun hp => ?_,fun hp => ?_⟩,fun hp => ?_⟩
  · have e := congrFun (BinaryView.fan_le v n b h _ (left_subset v b k (BinaryView.given v) hp)) l
    exact congrArg (fun z => if bit z then (1:ℤ) else 0) e
  · have e := congrFun (BinaryView.fan_le v n b h _ (right_subset v b k hp)) l
    exact congrArg (fun z => if bit z then (1:ℤ) else 0) e
  · exact congrArg ZMod.val (congrFun (BinaryView.label_le v n _ h (left_subset v b k ∅ hp)) l)

end
end UniformDigits.BinaryFanPaid
