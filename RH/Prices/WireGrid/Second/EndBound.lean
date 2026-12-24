module
public import RH.Prices.WireGrid.Second.EndCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One height is chosen after the first comparison. Increasing the number
of cells on each line absorbs the two connectors and the required precision. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight WireGeometry Finset
open scoped Classical Pointwise
namespace FiniteStock.Shifts.Second
variable {K ι I : Type} [Field K] [NumberField K] [TensorHeight.Rows K]
variable [Fintype ι] [Nonempty ι] {m n h : ℕ} {t : Ticket K ι I n} {A : Arms ι I}

def slots (ι : Type) [Fintype ι] (m : ℕ) : ℝ := (Fintype.card (ι × ι):ℝ)*(m+1)

def totalCost (t : Ticket K ι I n) (A : Arms ι I) (h m : ℕ) : ℝ :=
  (h*(lanes ι m:ℝ)) * ((m+1:ℝ)*(t.table.L + (∑ e, (A.bill t.table e:ℝ))) +
    2 * (Fintype.card (ι × ι):ℝ)*t.r)

omit [Nonempty ι] in
lemma lanes_pos (ι : Type) [Fintype ι] (m : ℕ) : 0 < lanes ι m :=
  pow_pos (Nat.succ_pos _) _

lemma card_cells (ι : Type) [Fintype ι] [Nonempty ι] (m : ℕ) :
    Fintype.card (Cell ι m) = lanes ι m*(m+1) := by
  rw [Fintype.card_fun,Fintype.card_fin,lanes,
    pow_sub_one_mul (Fintype.card_pos (α:=ι × ι)).ne']

def gap (t : Ticket K ι I n) (A : Arms ι I) (q : ℚ) : ℚ :=
  (Fintype.card (ι × ι):ℚ)*q - (t.table.L + ∑ e, A.bill t.table e)

def lastIndex (t : Ticket K ι I n) (A : Arms ι I) (q : ℚ) (z : ℝ) : ℕ :=
  terminalIndex (Fintype.card (ι × ι)) t.r (gap t A q) ⌊z⌋₊

omit [Nonempty ι] in
lemma enough {q : ℚ} (margin : t.table.L + (∑ e, A.bill t.table e) <
      (Fintype.card (ι × ι):ℚ)*q)
    (hpos : 0 < h) (z : ℝ) :
    let m := lastIndex t A q z
    totalCost t A h m + (t.r:ℝ)*(2+(h*lanes ι m:ℕ)*z) ≤
      slots ι m*(h*lanes ι m:ℕ)*q := by
  let a : ℝ := Fintype.card (ι × ι)
  let c : ℝ := t.table.L + (∑ e, (A.bill t.table e:ℝ))
  intro m
  have num : (2*(Fintype.card (ι × ι):ℚ)*t.r+t.r*(2+((⌊z⌋₊:ℚ)+1)))/gap t A q ≤
      (m:ℚ)+1 := (Nat.lt_floor_add_one _).le
  have rat := (div_le_iff₀ (show 0 < gap t A q from sub_pos.mpr margin)).mp num
  have upper := (Rat.cast_le (K:=ℝ)).mpr rat
  unfold gap at upper
  push_cast at upper
  have zle := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one z).le
    (Rat.cast_nonneg.mpr t.positive.le : (0:ℝ) ≤ t.r)
  have fit : 2*a*t.r+t.r*(2+z) ≤ ((m:ℝ)+1)*(a*q-c) := by
    dsimp only [a,c]
    linarith only [upper,zle]
  let P : ℝ := h*(lanes ι m:ℝ)
  have plenty : 1 ≤ P :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hpos) (Nat.one_le_cast.mpr (lanes_pos ..))
  have big := mul_le_mul_of_nonneg_left fit (zero_le_one.trans plenty)
  have room := mul_le_mul_of_nonneg_left plenty (Rat.cast_nonneg.mpr t.positive.le)
  rw [Nat.cast_mul]
  change P * ((m+1:ℝ)*c+2*a*t.r) + (t.r:ℝ)*(2+P*z) ≤ a*((m:ℝ)+1)*P*q
  linarith only [big,room]

end FiniteStock.Shifts.Second
end
