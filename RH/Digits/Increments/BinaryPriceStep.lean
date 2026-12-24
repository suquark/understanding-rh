import RH.Digits.Parameters.UniformPrice
import RH.Bounds.Cold.IceMany
import RH.Geometry.Width.Axis

/-! Reduce each lane's integer at its own assignment. -/
namespace UniformDigits.BinaryPrice

def bit {E : Type} {n : ℕ} (p : Fin n → E → ℤ) (e : E) (i : Fin n) : ZMod 2 :=
  p i e

end UniformDigits.BinaryPrice
