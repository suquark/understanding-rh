-- Modified for the binary construction. See NOTICE.
import RH.Digits.Holdings.OrderedPlane

/-! A positive sign leaves the site unchanged. -/

namespace UniformDigits.BinaryChoice.Order
open OAI.NumberTheory.Transcendence.Tensor (Plane)

@[simp] theorem move_true (u : Plane) : move true u = u := by
  ext i
  fin_cases i <;> rfl

end UniformDigits.BinaryChoice.Order
