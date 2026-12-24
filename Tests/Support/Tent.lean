-- Modified for the binary construction. See NOTICE.
import RH.Bounds.PrimePowers.Sensors.Tent

/-! The value at zero in the auxiliary interval example. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent
variable (t : Tent)

@[simp] theorem g_zero : t.g 0 = t.row.b := by
  refine le_antisymm (t.g_le.mpr ⟨by simp, fun j ↦ ?_⟩) (by simpa using t.row_le 0)
  simpa using (t.side_lt j).le

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent
