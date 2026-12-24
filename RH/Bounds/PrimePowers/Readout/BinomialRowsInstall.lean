import RH.Bounds.PrimePowers.Readout.BinaryRows
import RH.Digits.Recovery.BinomialBits

/-! Use every interval attached to the same integer and every output bit. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
namespace UniformDigits.BinomialRead.Rows
variable {ι L : Type} [Fintype ι] (A : ι → Intervals) (n w H : ℕ)

def bits (x : ι → L → ℤ) (y : Fin n → L → ℤ) : View Plane L :=
  View.join fun i => View.copy (site A n w i)
    (column (signal A n w x y i) (number A n w i))

end UniformDigits.BinomialRead.Rows
end
