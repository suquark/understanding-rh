import RH.Primes.Witnesses.BinaryMomentBinsResult
import RH.Primes.Bands.BinaryIntervalsScale

/-! The cutoff in the rational interval theorem covers the digit
threshold. All shift vectors use the same initial exponent. -/

open Real
namespace Disk.Binary

variable {ε : ℚ}

private theorem reserve (c : ℕ) (high : 16*100000 ≤ c)
    (hε : 0 < ε) (small : ε < 1/2) :
    16 * requestedJ ε ≤ ⌈(c:ℚ)/ε⌉₊ := by
  have le : (c:ℚ) ≤ (c:ℚ)/ε := by
    apply (le_div_iff₀ hε).mpr
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have start : c ≤ ⌈(c:ℚ)/ε⌉₊ := by exact_mod_cast le.trans (Nat.le_ceil _)
  have top : 16 * ⌈26/ε⌉₊ ≤ ⌈(c:ℚ)/ε⌉₊ := by
    have u : (432:ℚ) ≤ c := by exact_mod_cast (show 432 ≤ c by omega)
    have cmp : 16 * (26/ε+1) ≤ c/ε := by
      field_simp
      linarith only [small,u]
    have z := Nat.ceil_lt_add_one (by positivity : (0:ℚ) ≤ 26/ε)
    have bound := (mul_le_mul_of_nonneg_left z.le (by norm_num : (0:ℚ) ≤ 16)).trans
      (cmp.trans (Nat.le_ceil _))
    exact_mod_cast bound
  unfold requestedJ
  rcases max_choice 100000 ⌈26/ε⌉₊ with h|h
  · rw [h]
    exact high.trans start
  · rw [h]
    exact top

theorem requested_start (hε : 0 < ε) (small : ε < 1/2) (N : ℕ) :
    UniformDigits.OneParameters.threshold (requestedJ ε) ≤ requestedA ε N := by
  have hj := reserve C₀ (by decide) hε small
  have size : 16 * requestedJ ε ≤ requestedA ε N :=
    (hj.trans (Nat.le_add_left ..)).trans (le_max_right ..)
  have wire : 200 ≤ requestedA ε N :=
    ((by decide : 200 ≤ 16*100000).trans (Nat.mul_le_mul_left _ (requestedJ_ge ε))).trans size
  have clog : Nat.clog 2 (requestedJ ε) ≤ requestedJ ε :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  exact max_le wire ((Nat.mul_le_mul_left 16 clog).trans size)

def explicitPower (ε : ℚ) (N : ℕ) : ℕ :=
  (2 * requestedJ ε + 100) * requestedA ε N

def explicitX (ε : ℚ) (N : ℕ) : ℕ := 2 ^ explicitPower ε N

def explicitAnswers (ε : ℚ) (hε : 0 < ε) (N : ℕ)
    (e : Fin (C (requestedJ ε) (requestedA ε N)) → ℤ) : List (Option ℚ) :=
  binAnswers (requestedJ ε) (requestedA ε N) e ε hε

theorem explicitX_eq (ε : ℚ) (N : ℕ) :
    explicitX ε N = X (requestedJ ε) (requestedA ε N) := by
  unfold explicitX explicitPower X m b
  rw [mul_comm _ (requestedA ε N),pow_mul,pow_add,mul_comm 2 (requestedJ ε),pow_mul]

end Disk.Binary
