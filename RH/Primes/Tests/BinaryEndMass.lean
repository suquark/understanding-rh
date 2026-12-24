import RH.Primes.Tests.BinaryEndBase

/-! Exact arithmetic comparison. At period D_P, dividing by p and p²
is exact for each selected prime, including the empty product case. -/
noncomputable section
open Finset Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Disk.Binary

theorem period_pos (P : Finset Nat.Primes) : 0 < period P :=
  prod_pos fun p _ => pow_pos p.property.pos _

theorem growth_pos (P : Finset Nat.Primes) : 0 < growth P :=
  prod_pos fun p _ => pow_pos p.property.pos _

theorem log_growth (P : Finset Nat.Primes) :
    log (growth P) = (period P:ℝ) * ∑ p ∈ P, dLog p := by
  have hp (p : Nat.Primes) : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  unfold growth
  simp only [Nat.cast_prod,Nat.cast_pow]
  rw [log_prod (fun p _ => pow_ne_zero _ (hp p)),mul_sum]
  refine sum_congr rfl fun p h => ?_
  have h₂ : p.val^2 ∣ period P := dvd_prod_of_mem (fun v : Nat.Primes => v.val^2) h
  have h₁ : p.val ∣ period P := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h₂
  have sub : period P / p.val^2 ≤ period P / p.val := by
    rw [sq,← Nat.div_div_eq_div_mul]
    exact Nat.div_le_self ..
  rw [log_pow,Nat.cast_sub sub,Nat.cast_div h₁ (hp p),
    Nat.cast_div h₂ (by rw [Nat.cast_pow]; exact pow_ne_zero _ (hp p)),Nat.cast_pow,dLog]
  have hne := hp p
  field_simp

/-- The inequality is weak, including at a rational breakpoint. -/
theorem pass_iff {m : ℕ} (hm : 0 < m) (P : Finset Nat.Primes) :
    Pass m P ↔ ∑ p ∈ P, dLog p ≤ log 2 + 32 * log m / m := by
  have hd : 0 < (period P:ℝ) := by exact_mod_cast period_pos P
  have hg : 0 < (growth P:ℝ) := by exact_mod_cast growth_pos P
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold Pass
  rw [← Nat.cast_le (α:=ℝ), Nat.cast_pow, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,← log_le_log_iff (by positivity) (by positivity),
    log_pow,log_growth,log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  rw [mul_left_comm,mul_le_mul_iff_right₀ hd]
  rw [← mul_le_mul_iff_right₀ hm' (b := ∑ p ∈ P, dLog p),mul_add,
    mul_div_cancel₀ _ hm'.ne']

end Disk.Binary
