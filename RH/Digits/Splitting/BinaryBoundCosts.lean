import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The distance is Q^14 and the number of first-piece labels is 2 T Q^28.
The original height T₀ is at most 2^Q. A child split may have
height up to 3 T₀ Q^28 without changing the distance. The two geometric
losses together use at most one quarter of the tolerance 1/E.
-/

namespace UniformDigits.BinaryBound
open Real
noncomputable section
set_option exponentiation.threshold 510

variable {T T₀ N Q Z E : ℕ} {upperA upperB lower : ℝ}

theorem log_slack (ht : 0 < T) (hn : 0 < N) :
    let M := ((2 * T * N : ℕ) : ℝ)
    log (M + 2 * T) - log M ≤ 1 / (N : ℝ) := by
  dsimp only
  push_cast
  rw [← log_div (by positivity) (by positivity)]
  apply (log_le_sub_one_of_pos (by positivity)).trans
  rw [div_sub_one (by positivity), add_sub_cancel_left, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul]

theorem label_log (h4 : 4 ≤ Q) (ht₀ : 0 < T₀) (hp : T₀ ≤ 2 ^ Q)
    (ht : 0 < T) (hu : T ≤ 3 * T₀ * Q ^ 28) :
    log ((2 * T * Q ^ 28 : ℕ) : ℝ) ≤ 64 * (Q : ℝ) ^ 2 := by
  have hq : 4 ≤ (Q : ℝ) := by exact_mod_cast h4
  have hq0 : 0 < (Q : ℝ) := by linarith
  have hr : log (T₀ : ℝ) ≤ Q := by
    have hp' : (T₀ : ℝ) ≤ 2 ^ Q := by exact_mod_cast hp
    refine (log_le_log (by positivity) hp').trans ?_
    rw [log_pow]
    exact mul_le_of_le_one_right (by positivity) (by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hb : 2 * T * Q ^ 28 ≤ 6 * T₀ * Q ^ 56 := by
    calc
      _ ≤ 2 * (3 * T₀ * Q ^ 28) * Q ^ 28 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hu)
      _ = _ := by rw [show 56 = 28 + 28 by decide, pow_add]; ring
  have hN := pow_pos (by omega : 0 < Q) 28
  refine (log_le_log (Nat.cast_pos.mpr (by positivity)) (Nat.cast_le.mpr hb)).trans ?_
  change _ ≤ 64 * (Q : ℝ) ^ 2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow]
  push_cast
  nlinarith only [hq, hr, log_le_sub_one_of_pos hq0,
    log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num), mul_nonneg (sub_nonneg.mpr hq) hq0.le]

private theorem power_room {Q c : ℝ} (hq : 4 ≤ Q) (hc : c ≤ 4 ^ 9)
    {a b : ℕ} (hab : a + 9 ≤ b) : c * Q ^ a ≤ Q ^ b := by
  calc
    _ ≤ Q ^ 9 * Q ^ a := mul_le_mul_of_nonneg_right
      (hc.trans (pow_le_pow_left₀ (by norm_num) hq _)) (pow_nonneg (by linarith) _)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)

/-- The two losses are from simultaneous support and from enlarging
the second alphabet. Each uses at most 1/(8Q). -/
theorem loss_bound {Q z : ℝ} (hq : 4 ≤ Q) (hz : 0 ≤ z) (hzq : z ≤ Q) :
    8 * z ^ 2 / Q ^ 14 * (64 * Q ^ 2) + 4 * Q ^ 14 * (1 / Q ^ 28) ≤
      (1 / Q) / 4 := by
  have hq0 : 0 < Q := by linarith
  have ha : 8 * z ^ 2 / Q ^ 14 * (64 * Q ^ 2) ≤ 1 / (8 * Q) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ 8 * Q ^ 2 * (64 * Q ^ 2) * (8 * Q) := by gcongr
      _ = 4096 * Q ^ 5 := by ring
      _ ≤ _ := power_room hq (by norm_num) (by decide)
  have hb : 4 * Q ^ 14 * (1 / Q ^ 28) ≤ 1 / (8 * Q) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ = 32 * Q ^ 15 := by ring
      _ ≤ _ := power_room hq (by norm_num) (by decide)
  exact (add_le_add ha hb).trans_eq (by ring)

theorem fan_pay (h4 : 4 ≤ Q) (ht₀ : 0 < T₀) (hcap : T₀ ≤ 2 ^ Q)
    (hZ : Z ≤ Q) (he : 0 < E) (hE : E ≤ Q) (ht : 0 < T) (hu : T ≤ 3 * T₀ * Q ^ 28)
    (hb : 0 ≤ upperB) (hb' : upperB ≤ 4 * (Q : ℝ) ^ 14)
    (hdef : upperA + upperB - lower ≤ 8 * (Z : ℝ) ^ 2 / (Q : ℝ) ^ 14) :
    let M := ((2 * T * Q ^ 28 : ℕ) : ℝ)
    upperA * log M + upperB * log (M + 2 * T) - lower * log M ≤ (1 / (E : ℝ)) / 4 := by
  let M := ((2 * T * Q ^ 28 : ℕ) : ℝ)
  have hq : (4 : ℝ) ≤ Q := by exact_mod_cast h4
  have hN := pow_pos (by omega : 0 < Q) 28
  have hm : 1 ≤ M := by
    unfold M
    exact_mod_cast (show 1 ≤ 2 * T * Q ^ 28 from
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) ht) hN)
  have hgap : log (M + 2 * T) - log M ≤ 1 / (Q : ℝ) ^ 28 := by
    rw [← Nat.cast_pow]
    exact log_slack ht hN
  calc
    _ = (upperA + upperB - lower) * log M + upperB * (log (M + 2 * T) - log M) := by ring
    _ ≤ 8 * (Z : ℝ) ^ 2 / (Q : ℝ)^14 * (64 * (Q : ℝ)^2) +
        4 * (Q : ℝ)^14 * (1 / (Q : ℝ)^28) :=
      add_le_add (mul_le_mul hdef (label_log h4 ht₀ hcap ht hu) (log_nonneg hm) (by positivity))
        ((mul_le_mul_of_nonneg_left hgap hb).trans
          (mul_le_mul_of_nonneg_right hb' (by positivity)))
    _ ≤ _ := (loss_bound hq (Nat.cast_nonneg Z) (Nat.cast_le.mpr hZ)).trans
      (div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (Nat.cast_le.mpr hE)) (by norm_num))

end
end UniformDigits.BinaryBound
