import RH.Primes.Tests.BinaryEndBase
import RH.Digits.Parameters.OneParameters

/-! The starting position is m. The choice of J and t determines all
parameters of the table, independently of shifts and test primes. -/
open UniformDigits
namespace Disk.Binary
variable {J t : ℕ}

theorem input_stop (J t : ℕ) (ht : OneParameters.threshold J ≤ t) :
    m J t < m J t * b t ^ 2 := by
  have ht' : 1 ≤ t := (by decide : 1 ≤ 200).trans (le_trans (le_max_left _ _) ht)
  have hb : 1 < b t := Nat.pow_le_pow_right (by decide : 0 < 2) ht'
  exact lt_mul_of_one_lt_right (m_pos J t) (one_lt_pow₀ hb (by decide))

/-- Use the first actual position. No band or mask is an argument. -/
def input (hJ : 100000 ≤ J) (ht : OneParameters.threshold J ≤ t) : OneParameters.Input :=
  OneParameters.paper J t ((2^t)^J) hJ ht le_rfl (input_stop J t ht)

end Disk.Binary
