import RH.Primes.Bands.BinaryIntervalsCells
import RH.Digits.Parameters.BinaryComputeInput
import RH.Bounds.PrimePowers.Schedule.BinaryExchangeThreshold

/-! One integer starting index for both the digit program and the
initial windows. The fixed but large reserve extra is never expanded. -/

open Real Filter UniformDigits
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Disk.Binary
namespace Intervals

def start (J : ℕ) : ℕ :=
  max (OneParameters.threshold J) (BinaryExchange.firstIndex J extra)

structure Size (J t : ℕ) : Prop extends BinaryExchange.Bounds J t extra where
  threshold : OneParameters.threshold J ≤ t
  four : 4 ≤ m J t

variable {J t : ℕ}

theorem at_start (hJ : 100000 ≤ J) (ht : start J ≤ t) : Size J t := by
  obtain ⟨program,exchange⟩ := max_le_iff.mp ht
  have small := BinaryExchange.at_index hJ exchange
  have hm : 4 ≤ m J t := (le_trans (by decide : 4 ≤ 32) small.base).trans
    (Nat.le_self_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 100000) hJ)) _)
  exact ⟨small,program,hm⟩

end Intervals
end Disk.Binary
