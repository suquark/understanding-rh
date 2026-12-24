import Supplement.Recovery.RecoveryCircle

/-! Local subtraction of the pole coming from the square terms. -/
noncomputable section
open scoped ComplexConjugate Topology
open Filter Disk.PrimePoles Disk.PrimeRadius Metric OAI.NumberTheory.ExtendedRiemannHypothesis.Primes Ordinary
namespace Disk.Recovery
open private regular analytic_regular from RH.Analysis.Windows.DirectDirichlet
variable {α c u : ℝ} {a z : ℂ}

lemma wall_gt (ha : 0 < α) : 1 < wall α := by unfold wall; exact lt_add_of_pos_right _ (by positivity)

lemma wall_norm (ha : 0 < α) : ‖(wall α : ℂ)‖ = wall α := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans (wall_gt ha))]

/-- The square term of the ordinary logarithmic derivative contributes
one further simple fraction. Remove it before continuing past Re s = 1/2. -/
def smooth (s : ℂ) := -regular s + regular (2*s) - LSeries oddCorrection s

theorem regular_smooth (rh : RiemannHypothesis) {s : ℂ} (hs : 1/3 < s.re) :
    AnalyticAt ℂ (fun w => smooth w + (count s:ℂ)/(w-s)) s := by
  have h2 : 1/2 < (2*s).re := by simp; linarith
  have hn : count (2*s) = 0 := by
    by_cases j : 2*s = 1
    · rw [j,count_zero,riemannZeta₁_one]; exact one_ne_zero
    apply (count_away j).mpr
    exact fun eq => h2.ne' (zeta_line rh (by linarith) eq)
  have hb : AnalyticAt ℂ regular (2*s) := by simpa [hn] using analytic_regular (2*s)
  have he := LSeries_analyticOnNhd oddCorrection s (odd_abscissa.trans_lt (EReal.coe_lt_coe_iff.mpr hs))
  apply ((((analytic_regular s).neg).add
    (hb.comp (show AnalyticAt ℂ (fun w : ℂ => 2*w) s by fun_prop))).sub he).congr
  filter_upwards with w
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply,Function.comp_apply,smooth]
  ring

theorem regular_site (rh : RiemannHypothesis) (ha : 0 < α) (hz : ‖z‖ < outer α) :
    AnalyticAt ℂ (fun w => smooth (arg α w) - order α z / (α:ℂ) / (w-z)) z := by
  have h : AnalyticAt ℂ (arg α) z := by unfold arg; fun_prop
  apply ((regular_smooth rh (inside ha hz)).comp h).congr
  filter_upwards with w
  simp only [Function.comp_apply,order,
    show arg α w - arg α z = -(α:ℂ) * (w-z) by unfold arg; ring,
    div_mul_eq_div_div, div_neg]
  ring

lemma no_root (h : riemannZeta (arg α a) ≠ 0) : order α a = 0 := by
  by_cases j : arg α a = 1
  · simp only [order,j,Nat.cast_eq_zero,count_zero,riemannZeta₁_one,ne_eq,one_ne_zero,not_false_eq_true]
  simp [order,(count_away j).mpr h]

/-- Corrected generating function. At a zero the value assigned to
the singular quotient is immaterial. -/
def seriesValue (α c u : ℝ) (z : ℂ) :=
  weight α c u z * (α:ℂ) * smooth (arg α z) +
    dslope (weight α c u) (wall α : ℂ) z / 2 - dslope (weight α c u) 1 z

def principalRest (α c u : ℝ) (a z : ℂ) :=
  weight α c u z * (α:ℂ) * (smooth (arg α z) - order α a / (α:ℂ) / (z-a)) +
    order α a * dslope (weight α c u) a z +
    dslope (weight α c u) (wall α : ℂ) z / 2 - dslope (weight α c u) 1 z

lemma regular_pole (rh : RiemannHypothesis) (ha : 0 < α) (hz : ‖z‖ < outer α) (c u : ℝ) :
    AnalyticAt ℂ (principalRest α c u z) z := by
  have hd p := (entire_slope (weight_diff α c u) p).analyticAt z
  exact ((((((weight_diff α c u).analyticAt z).mul analyticAt_const).mul
    (regular_site rh ha hz)).add (analyticAt_const.mul (hd z))).add
      ((hd (wall α:ℂ)).div_const)).sub (hd 1)

theorem principal (ha : 0 < α) (c u : ℝ) (hne : z ≠ a) :
    seriesValue α c u z = principalRest α c u a z + PrimePoles.residue α c u a / (z-a) := by
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  have h := sub_ne_zero.mpr hne
  rw [seriesValue,principalRest,PrimePoles.residue,dslope_of_ne _ hne,slope_def_field]
  field_simp
  ring

end Disk.Recovery
end
