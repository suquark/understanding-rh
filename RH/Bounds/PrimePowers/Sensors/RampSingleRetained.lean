-- Modified for the v2 source cleanup. See NOTICE.
import RH.Bounds.PrimePowers.Sensors.RampBandBase
import RH.Primes.Bands.BinaryIntervalsLarge

/-! The endpoint of the moving window shrinks to zero. -/
noncomputable section
open Real Filter Topology Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Disk.Binary Disk.Binary.Sensor
open scoped Classical

namespace RampBand
variable {J t H : ℕ}

theorem powerX (J t : ℕ) :
    (X J t:ℝ) = (2:ℝ)^(t*J*2 + t*100) := by
  simp only [X,m,b,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,←pow_add]

theorem seed_bound (hj : 100000 ≤ J) (size : 20*J*t ≤ H) :
    seed H ≤ (b t:ℝ)/X J t := by
  have bp : (1:ℝ) ≤ b t := by exact_mod_cast b_pos t
  apply le_trans _ (div_le_div_of_nonneg_right bp (Nat.cast_nonneg (X J t)))
  rw [seed,σ,Nat.mul_one,powerX]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  have hjt := Nat.mul_le_mul_left t hj
  rw [show 20*J*t = 20*(t*J) by ring] at size
  omega

end RampBand
end
