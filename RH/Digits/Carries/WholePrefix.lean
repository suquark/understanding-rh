import RH.Digits.Assembly.WholeTable
import RH.Digits.Increments.BinaryPriceStep

/-! The next bit uses the carry at the origin and one bit of the right
share. The table at the midpoint retains all bits already determined. -/
namespace UniformDigits.Whole
open BinaryCompute
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window
noncomputable section

variable (v : Params) (n j : ℕ)

/-- After subtracting the local correction, the summand at i is a
multiple of 2^i. The equality with z minus U⁺ minus C is proved below. -/
def scaled (i : Index v) (l : Fin n) (b : Block v n i) : ℤ :=
  (2:ℤ)^i.val * (o v n i l b.1 - uPlus v n i l b / 2^i.val)

/-- A_j, with no data from position j or later. -/
def before (e : Assign v n) (l : Fin n) : ℤ :=
  ∑ i : Index v, if i.val < j then scaled v n i l (e i) else 0

def digitTotal (e : Assign v n) (l : Fin n) : ℤ :=
  ∑ i : Index v, scaled v n i l (e i)

/-- A fixed assignment on inactive positions makes the assignment type
independent of the prefix length. Only positions strictly before j remain. -/
def cut (e : Assign v n) (i : Index v) :=
  if i.val < j then e i else blockZero v n i

def carry (e : Assign v n) (l : Fin n) : ZMod 2 :=
  ((before v n j e l / (2:ℤ)^j : ℤ) : ZMod 2)

def upperBit (i : Index v) (b : Block v n i) (l : Fin n) : ZMod 2 :=
  ((uPlus v n i l b / (2:ℤ)^i.val : ℤ) : ZMod 2)

def nextBit (i : Index v) (e : Assign v n) : Fin n → ZMod 2 :=
  carry v n i.val e + BinaryPrice.bit (o v n i) (proj v n i e) - upperBit v n i (e i)

/-- The stored bits are indexed by all positions, padded by zero at i ≥ j. -/
def history : View Plane (Assign v n) :=
  (stage v n).comap (cut v n j) ⊔
    View.copy axis (fun e (i : Index v) => if i.val < j then nextBit v n i e else 0)

theorem held_upperBit (i : Index v) :
    (atFull v n i).center.Holds (xPlus (splitHeight v)) (upperBit v n i) :=
  (atPlus v n i).map (fun a l => ((((a l).val:ℤ) / (2:ℤ)^i.val : ℤ) : ZMod 2))

end
end UniformDigits.Whole
