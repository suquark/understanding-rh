import RH.Bounds.PrimePowers.Sensors.BinarySensorInitial

/-! One endpoint for the full output window. -/
noncomputable section
open Disk.Binary.Sensor

namespace RampBand
def seed (H : ℕ) : ℝ := σ H 1
theorem seed_pos (H : ℕ) : 0 < seed H := σ_pos ..
end RampBand
end
