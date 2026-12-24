import RH.Primes.Bands.BinaryIntervals

/-! No dilation centre below b/X can bring a prime p ≤ m into the core.
This is needed on the whole window, including the two endpoints. -/

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Disk.Binary

variable {J t : ℕ} {L core B : Band}

theorem Initial.large (h : Initial J t L core B) (hj : 100000 ≤ J) (ht : 1 ≤ t)
    {x : ℝ} (hx : 0 < x) (hup : x ≤ (b t:ℝ)/X J t)
    (p : Nat.Primes) (hp : p ∈ core.primes x) : m J t < p.val := by
  have hb₂ : 2 ≤ b t := Nat.le_self_pow (by omega : t ≠ 0) 2
  have hm₂ : 2 ≤ m J t := hb₂.trans (Nat.le_self_pow (by omega : J ≠ 0) _)
  have hb : 1 < (b t:ℝ) := by exact_mod_cast hb₂
  have hm : 1 < (m J t:ℝ) := by exact_mod_cast hm₂
  have hb₀ : 0 < (b t:ℝ) := zero_lt_one.trans hb
  have hm₀ : 0 < (m J t:ℝ) := zero_lt_one.trans hm
  have hX : 0 < (X J t:ℝ) := by exact_mod_cast X_pos J t
  have lo := (h.regular.subset (h.regular.core_subset (core.mem_primes.mp hp))).1
  by_contra! hn
  have test := lo.trans (mul_le_mul hup (Nat.cast_le.mpr hn) (Nat.cast_nonneg _) (hx.trans_le hup).le)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hb₀ hX, one_mul, X_cast, Xval] at test
  apply test.not_gt
  rw [show (b t:ℝ)*m J t*b t = (m J t:ℝ)*(b t:ℝ)^2 by ring]
  have sq : (m J t:ℝ) < (m J t:ℝ)^2 := by
    simpa [sq] using mul_lt_mul_of_pos_left hm hm₀
  exact (mul_lt_mul_of_pos_right sq (by positivity : 0 < (b t:ℝ)^2)).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le (by decide)) (by positivity))

end Disk.Binary
