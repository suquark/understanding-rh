import RH.Analysis.Poles.BinaryPeaks
import RH.Analysis.PrimeCounts.BinaryMomentCore
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Retain the exponent log m / log X when passing from the finite
moment bound to a nearest pair. The logarithmic loss in the numerator
can be absorbed in any strictly positive loss in the exponent. -/
noncomputable section
open Filter Real
namespace Disk.Binary

theorem log_m {J t : ℕ} (hb : 1 < b t) :
    log (m J t) = ((J:ℝ)/(2*J+100)) * T J t := by
  unfold T m
  rw [primeLog J hb,Nat.cast_pow,log_pow]
  field_simp

theorem exponential_majorant {J : ℕ} {κ : ℝ} (hκ : κ < (J:ℝ)/(2*J+100)) :
    ∀ᶠ t : ℕ in atTop, (32*log (m J t)+3) / m J t ≤ 2 * exp (-κ*T J t) := by
  let r := (J:ℝ)/(2*J+100)
  let d := r-κ
  have hd : 0 < d := sub_pos.mpr hκ
  have h₁ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 d hd).comp
    (T_tendsto J)).const_mul (32*r)
  have h₀ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 d hd).comp
    (T_tendsto J)).const_mul 3
  filter_upwards [(h₁.add h₀).eventually_le_const (by ring_nf; norm_num : _ < (2:ℝ)),
    b_tendsto.eventually_gt_atTop 1] with t small hb
  change 32*r*(T J t ^ (1:ℝ)*exp (-d*T J t)) +
    3*(T J t ^ (0:ℝ)*exp (-d*T J t)) ≤ 2 at small
  rw [Real.rpow_one,Real.rpow_zero,one_mul] at small
  have lm : log (m J t) = r*T J t := log_m hb
  have hm : 0 < (m J t : ℝ) := by exact_mod_cast m_pos J t
  have ratio : exp (-d*T J t) = exp (κ*T J t) / m J t := by
    conv_rhs => rhs; rw [←exp_log hm]
    rw [←exp_sub,lm]
    congr 1
    unfold d
    ring
  apply le_of_mul_le_mul_right _ (exp_pos (κ*T J t))
  rw [mul_assoc 2,←exp_add,neg_mul,neg_add_cancel,exp_zero,mul_one,lm]
  rw [ratio] at small
  exact (le_of_eq (by ring)).trans small

end Disk.Binary
