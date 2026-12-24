module
public import RH.Prices.WireGrid.Order.FlowCheck
import Mathlib.Tactic.Ring

/-! For rational height requests, check the exact side length used by
Frame.valid and the integer for the final height adjustment. -/
@[expose] public section
namespace WireStock.Arithmetic
def request (k a m : ℕ) : ℚ := 2*k + (a:ℚ)/m

def side (r gap : ℚ) (A m k a : ℕ) : ℕ :=
  ⌊(2*A*r+r*(2+((⌊request k a m⌋₊:ℚ)+1)))/gap⌋₊ + 1

def scalar (m P k a : ℕ) (sum : ℚ) : ℤ :=
  ⌈sum+1+P*request k a m⌉

-- A larger height and a smaller margin both increase the number of cells.
#guard request 3 8 4 == 8
#guard side (1/3) (1/4) 3 4 3 8 == 23
#guard side (1/3) (1/5) 3 4 3 8 == 29
#guard side (1/3) (1/4) 3 4 6 8 == 31
#guard scalar 4 3 3 8 (-32) == -7
#guard scalar 4 3 3 8 (-65/2) == -7
#guard scalar 4 3 3 8 (1/3) == 26

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open FiniteStock
open scoped Classical
noncomputable section
variable {K S : Type} [Field K] [NumberField K] [Rows K]

lemma floor (x : ℚ) : ⌊(x:ℝ)⌋₊ = ⌊x⌋₊ := by
  rcases le_total x 0 with neg|pos
  · rw [Nat.floor_of_nonpos (Rat.cast_nonpos.mpr neg),Nat.floor_of_nonpos neg]
  apply (Nat.floor_eq_iff (Rat.cast_nonneg.mpr pos : (0:ℝ) ≤ x)).mpr
  exact_mod_cast ((Nat.floor_eq_iff pos).mp (rfl : ⌊x⌋₊ = _))

lemma ceil (x : ℚ) : ⌈(x:ℝ)⌉ = ⌈x⌉ := by
  apply Int.ceil_eq_iff.mpr
  exact_mod_cast Int.ceil_eq_iff.mp (rfl : ⌈x⌉ = _)

lemma request_eq (k : ℕ) (s : Obj K S) :
    2*(k:ℝ)+Reserve.cost s/total K =
      (request k (Reserve.cost s) (Reserve.count K):ℝ) := by
  rw [Reserve.total_eq,request]
  push_cast
  rfl

open FiniteStock.Shifts.Second

lemma side_eq (r gap : ℚ) (A k : ℕ) (s : Obj K S) :
    terminalIndex A r gap ⌊2*(k:ℝ)+Reserve.cost s/total K⌋₊+1 =
      side r gap A (Reserve.count K) k (Reserve.cost s) := by
  rw [request_eq,side,floor,terminalIndex]

lemma scalar_eq {D : Type} [Fintype D] (g : D → ℚ) (P k : ℕ) (s : Obj K S) :
    ⌈(∑ i,(g i:ℝ))+1+P*(2*(k:ℝ)+Reserve.cost s/total K)⌉ =
      scalar (Reserve.count K) P k (Reserve.cost s) (∑ i,g i) := by
  rw [request_eq,scalar,←ceil,Rat.cast_add,Rat.cast_add,Rat.cast_sum]
  push_cast
  rfl

lemma sufficient {ι I : Type} [Fintype ι] [Nonempty ι] {V : Menu K I}
    (d : Flow.Frame K ι I V) (k : ℕ) (s : Obj K S) :
    let m := side d.ticket.r (gap d.ticket d.A d.q) (Fintype.card (ι × ι))
      (Reserve.count K) k (Reserve.cost s) - 1
    let z := 2*(k:ℝ)+Reserve.cost s/total K
    let M := Fintype.card (Cable.Perms ι m)
    ∀ h : ℕ, 0 < h →
      (M:ℝ)*totalCost d.ticket d.A h m + d.ticket.r*(2+(h*lanes ι m*M:ℕ)*z) ≤
        (Fintype.card (Slot ι m):ℝ)*(h*lanes ι m*M:ℕ)*d.q := by
  rw [← side_eq,Nat.add_sub_cancel]
  intro m z M h hh
  exact Cable.capacity d.room hh z

#print axioms side_eq
#print axioms scalar_eq
#print axioms sufficient
end
end WireStock.Arithmetic
end
