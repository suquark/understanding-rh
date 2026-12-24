module
public import RH.Prices.WireGrid.Second.EndData
import Mathlib.Tactic.Ring

/-! A side has m+1 cells. There are m entries for each direction and
one further entry per direction. Exactly one of the latter carries the
variable site. A joint exchanges this entry with one earlier entry. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace FiniteStock.Shifts.Second

abbrev Slot (ι : Type) (m : ℕ) := ((ι × ι) × Fin m) ⊕ (ι × ι)

variable {ι I : Type} {n m : ℕ} [Fintype ι]
theorem card_slot (ι : Type) [Fintype ι] (m : ℕ) :
    (Fintype.card (Slot ι m) : ℝ) = Fintype.card (ι × ι) * (m+1:ℝ) := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  push_cast
  ring

def fill (R : Chart ι I n) (c : Cell ι m) : Slot ι m → Option I
  | .inl (d,i) => some (if i.val < (c d).val then R.right d else R.left d)
  | .inr _ => none

variable [Nonempty ι]

def special : Slot ι m := .inr (Classical.arbitrary _)

def column (R : Chart ι I n) (c : Cell ι m) (x : I) (q : Slot ι m) :=
  if q = special then some x else fill R c q

end FiniteStock.Shifts.Second
end
