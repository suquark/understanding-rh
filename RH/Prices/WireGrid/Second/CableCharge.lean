module
public import RH.Prices.WireGrid.Direct.DirectTariff
public import RH.Prices.WireGrid.Direct.DirectFunding
public import RH.Prices.WireGrid.Second.CableJoin
public import RH.Prices.WireGrid.Second.EndBound
import Mathlib.Tactic.Ring

/-! One connector uses the listed bit for every column. Their total
charge is independent of the permutation in this cell. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight Finset
open scoped Classical Pointwise
namespace FiniteStock.Shifts.Second.Cable
open Direct
variable {K ι I S : Type} [Field K] [Fintype ι] [Nonempty ι] {n m h : ℕ}

lemma connector [Fintype I] (t : Inputs K ι I n) (A : Arms ι I) (f : Base ι I → S)
    (c : Cell ι m) (π : Perms ι m) (x : I) (v : Far.End ι) :
    ColumnCosts (tariff t A f) (χ f)
      (bit K (put S t.table (c,π) x) (.inl (f (.inr v)))) (arm t.table A c x v) := by
  rw [←site_sum t.table A c π x v]
  refine ⟨_,le_rfl,fun p => ?_⟩
  rw [bit,← Raw.map_obj,Raw.map_edge,value]
  exact Affordable.input (tariff t A f)
    (Sum.inr (Sum.inr (Sum.inr (site t.table (c,π) x p,v))) : Item t)

variable [NumberField K] [TensorHeight.Rows K]
    {t : Ticket K ι I n} {A : Arms ι I}

omit [Nonempty ι] in
lemma capacity {q : ℚ} (margin : t.table.L + (∑ e, A.bill t.table e) <
      (Fintype.card (ι × ι):ℚ)*q) (hpos : 0 < h) (z : ℝ) :
    let m := lastIndex t A q z
    let M := Fintype.card (Perms ι m)
    (M:ℝ)*totalCost t A h m + (t.r:ℝ)*(2+(h*lanes ι m*M:ℕ)*z) ≤
      (Fintype.card (Slot ι m):ℝ)*(h*lanes ι m*M:ℕ)*q := by
  intro m M
  have pos : 0 < M := Fintype.card_pos
  have cost : (M:ℝ)*totalCost t A h m = totalCost t A (h*M) m := by
    rw [totalCost,totalCost,Nat.cast_mul]
    ring
  rw [cost,Nat.mul_right_comm h (lanes ι m) M,card_slot]
  exact enough margin (Nat.mul_pos hpos pos) z

end FiniteStock.Shifts.Second.Cable
end
