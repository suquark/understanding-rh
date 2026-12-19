import RH.Analysis.Translations.PhaseSamples
import RH.Analysis.Poles.PrimeSignalInput
import RH.Analysis.Poles.NearestInput

/-! Multiply both estimates by r^k, with r the modulus of the nearest pole.
If α log r < κ, the arithmetic upper bound tends to zero. The analytic
remainder also tends to zero since the next contour has radius R > r. -/
noncomputable section
open Filter Topology Asymptotics Real
open ResidueGrowth.Ordinary
namespace Disk

private lemma signal_decay {T : ℕ → ℝ} (ht : Tendsto T atTop atTop)
    {d : ℝ} (hd : 0 < d) (B M : ℝ) :
    Tendsto (fun A => M * exp (-(d*T A)+B)) atTop (𝓝 0) := by
  have hn : Tendsto (fun A => -(d*T A)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (ht.const_mul_atTop hd)
  simpa using (tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atTop B hn)).const_mul M

private lemma signal_arithmetic {α r : ℝ} (ha : 0 < α) (hr : 1 < r) (κ : ℝ)
    {T : ℝ} (ht : 0 ≤ T) :
    (2 * exp (-κ*T)) * r^⌊α*T⌋₊ ≤ 2 * exp (-((κ-α*log r)*T)+0) := by
  have rp := zero_lt_one.trans hr
  rw [mul_assoc,←exp_log (pow_pos rp ⌊α*T⌋₊),log_pow,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg ha.le ht))
    (log_pos hr).le]

private lemma signal_error {α r R M C u T : ℝ}
    (hr : 1 < r) (hR : r < R) (hM : 0 ≤ M)
    (small : C*u ≤ α*(log R-log r)/2*T) :
    M * exp (C*u) / R^⌊α*T⌋₊ * r^⌊α*T⌋₊ ≤
      M * exp (-(α*(log R-log r)/2*T)+(log R-log r)) := by
  have rp := zero_lt_one.trans hr
  have hp := rp.trans hR
  have gap := sub_pos.mpr (log_lt_log rp hR)
  rw [mul_div_assoc,mul_assoc,←exp_log (pow_pos hp ⌊α*T⌋₊),
    ←exp_log (pow_pos rp ⌊α*T⌋₊),log_pow,log_pow,←exp_sub,←exp_add]
  apply mul_le_mul_of_nonneg_left _ hM
  apply exp_le_exp.mpr
  linarith only [small,mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (α*T)) gap]

/-- These two inputs are the only interfaces between the arithmetic test
and the nearest-pair calculation. -/
theorem nearest_of_wave (all : ResidueGrowth.Grid.AllNatural) (wave : PrimeWaveBound) : NearestBound := by
  intro J hJ α h4 budget a R hr hR inside hi ha zero pair
  have hp : 0 < α := by linarith
  have hc : 0 < log q := log_pos (by exact_mod_cast (by decide : 1 < q))
  obtain ⟨L,M,C,θ,hL,hM,main⟩ := wave α (log q) a R h4 hc hr hR inside hi ha zero pair
  obtain ⟨T,U,ht,hu,little,phase,bound⟩ := prime_phase_samples all J hJ α budget
    (α*a.im) (mul_pos hp hi).ne' θ
  let r := ‖a‖
  let κ := primeKappa J
  change κ ≤ α * log r
  by_contra! strict
  have d₁ : 0 < κ-α*log r := sub_pos.mpr strict
  have gap : 0 < log R - log r := sub_pos.mpr (log_lt_log (zero_lt_one.trans hr) hR)
  have d₂ : 0 < α*(log R-log r)/2 := by positivity
  have vanish := (signal_decay ht d₁ 0 2).add (signal_decay ht d₂ (log R-log r) M)
  have impossible : L/2 ≤ 0+0 := by
    apply ge_of_tendsto vanish
    filter_upwards [ht.eventually_ge_atTop 0,hu.eventually_ge_atTop 0,bound,
      phase.eventually_const_le (by norm_num : (1:ℝ)/2 < 1),
      (little.const_mul_left C).bound d₂] with A t u up aligned small
    let k := ⌊α*T A⌋₊
    have rp : 0 < r^k := pow_pos (zero_lt_one.trans hr) _
    have large : 1 ≤ exp (α*(a.re-1)*U A) :=
      one_le_exp (mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr ha.le)) u)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg t] at small
    have rem := signal_error hr hR hM ((le_abs_self _).trans small)
    have main' := main (U A) u k
    calc
      L/2 = L*1*(1/2) := by ring
      _ ≤ L * exp (α*(a.re-1)*U A) * cos (α*a.im*U A+θ k) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left large hL.le) aligned (by norm_num)
          (by positivity)
      _ = L * exp (α*(a.re-1)*U A) / r^k * cos (α*a.im*U A+θ k) * r^k := by
        rw [div_mul_eq_mul_div,div_mul_cancel₀ _ rp.ne']
      _ ≤ (2*exp (-κ*T A) + M * exp (C*U A)/R^k) * r^k :=
        mul_le_mul_of_nonneg_right (main'.trans (add_le_add_left up _)) rp.le
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (signal_arithmetic hp hr κ t) rem
  linarith only [hL,impossible]

end Disk
