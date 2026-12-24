-- Modified for the v2 source cleanup. See NOTICE.
import RH.Bounds.PrimePowers.Low.Near
import RH.Bounds.PrimePowers.Gain.Window
import RH.Primes.Bands.BandOps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The single output row reaches the destination on [σ/4,σ/2],
which is a full binary period. -/

noncomputable section
namespace Disk.Binary.Sensor

open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Primes

def σ (H i : ℕ) : ℝ := 1 / (2:ℝ)^(H*i)

theorem σ_pos (H i : ℕ) : 0 < σ H i := by unfold σ; positivity

end Disk.Binary.Sensor
