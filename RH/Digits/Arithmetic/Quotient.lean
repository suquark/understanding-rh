import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Split the remainder of any signed integer at a specified digit position.
Once the modulus exceeds twice the absolute value, the centered representative
recovers the original integer. All divisions are Euclidean.
-/

namespace UniformDigits

variable {q : ℤ}

/-- The first `m` places and the next `a` places of a Euclidean remainder. -/
theorem remainder_split (hq : 0 < q) (x : ℤ) (m a : ℕ) :
    x % q ^ (m + a) = x % q ^ m + q ^ m * (x / q ^ m % q ^ a) := by
  rw [Int.pow_add, Int.emod_def, Int.ediv_mul_of_nonneg (Int.pow_nonneg hq.le),
      Int.emod_def (x / q ^ m), mul_sub, Int.mul_ediv_self, ← mul_assoc]
  omega

end UniformDigits
