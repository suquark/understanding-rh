-- Modified for the binary proof. See NOTICE.
import RH.Analysis.PrimeCounts.PrimeSum

/-! Multiply both estimates by r^k, with r the modulus of the nearest pole.
If α log r < κ, the arithmetic upper bound tends to zero. The analytic
remainder also tends to zero since the next contour has radius R > r. -/
noncomputable section
open Filter Topology Asymptotics Real
namespace Disk

private lemma signal_decay {T : ℕ → ℝ} (ht : Tendsto T atTop atTop)
    {d : ℝ} (hd : 0 < d) (B M : ℝ) :
    Tendsto (fun A => M * exp (-(d*T A)+B)) atTop (𝓝 0) := by
  have hn : Tendsto (fun A => -(d*T A)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (ht.const_mul_atTop hd)
  simpa using (tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atTop B hn)).const_mul M

private lemma signal_arithmetic {α r : ℝ} (hr : 1 < r) (κ : ℝ)
    {T : ℝ} {k N : ℕ} (hk : (k:ℝ) ≤ α*T + N) :
    (2 * exp (-κ*T)) * r^k ≤ 2 * exp (-((κ-α*log r)*T)+N*log r) := by
  rw [mul_assoc,← exp_log (pow_pos (zero_lt_one.trans hr) k),log_pow,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hk (log_pos hr).le])

private lemma signal_error {α r R M C u T : ℝ}
    (hr : 1 < r) (hR : r < R) (hM : 0 ≤ M)
    {k : ℕ} (hk : α*T < (k:ℝ)+1) (small : C*u ≤ α*(log R-log r)/2*T) :
    M * exp (C*u) / R^k * r^k ≤
      M * exp (-(α*(log R-log r)/2*T)+(log R-log r)) := by
  have rp := zero_lt_one.trans hr
  have hp := rp.trans hR
  have gap := sub_pos.mpr (log_lt_log rp hR)
  rw [mul_div_assoc,mul_assoc,←exp_log (pow_pos hp k),
    ←exp_log (pow_pos rp k),log_pow,log_pow,←exp_sub,←exp_add]
  apply mul_le_mul_of_nonneg_left _ hM
  apply exp_le_exp.mpr
  linarith only [small,mul_lt_mul_of_pos_right hk gap]

end Disk
