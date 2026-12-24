import RH.Primes.Tests.BinaryEndBase

open Disk.Binary

private theorem larger_power (e : ℕ) (h : 128 ≤ e) :
    (2:ℕ)^128 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem extra_comparison : extra ≤ 1250 * (2:ℕ)^10000000 + 165000 := by
  have h := larger_power 10000000 (by decide)
  exact (Nat.mul_le_mul (by decide : 1024 ≤ 1250) h).trans (Nat.le_add_right ..)
theorem cap_comparison :
    C₀ ≤ 1024 * (14 * (1250 * (2:ℕ)^10000000 + 165000) + 512) := by
  have h := larger_power 10000000 (by decide)
  change 16384 * (1024 * (2:ℕ)^128) ≤ _
  rw [← Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul (by decide : 16384 * 1024 ≤ 1024 * (14 * 1250)) h)
    (by
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 1024 ((Nat.mul_le_mul_left 14 (Nat.le_add_right ..)).trans (Nat.le_add_right ..)))
#print axioms extra_comparison
#print axioms cap_comparison
example : extra = 1024 * 2^128 := rfl
example : C₀ = 16384 * extra := rfl
