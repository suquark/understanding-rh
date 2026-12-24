module
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

/-! Integer scales for a given rational rate and budget. Sum the input
costs with repetitions. The side length is one more than the final index. -/
@[expose] public section
namespace FiniteStock.Shifts

def inputLength (r τ : ℚ) (total : ℕ) : ℕ :=
  ⌊r/(τ/2) * (total:ℚ)⌋₊ + 1

namespace Second

def terminalIndex (a : ℕ) (r margin : ℚ) (height : ℕ) : ℕ :=
  ⌊(2*a*r+r*(2+((height:ℚ)+1)))/margin⌋₊

end Second
end FiniteStock.Shifts
end
