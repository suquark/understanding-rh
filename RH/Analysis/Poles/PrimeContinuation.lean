import RH.Analysis.Poles.PrimeCorrection
import RH.Analysis.Poles.PrimePoleWindow
import RH.Analysis.Poles.CircleBound

/-! Continue the centered series through the half-plane boundary, with a single
local identity for the ordinary zeros and the real pole from square indices. -/
noncomputable section
open Disk Disk.PrimePoles Filter Metric Set FormalMultilinearSeries
open scoped Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes Ordinary
open private regular regular_eq analytic_regular from RH.Analysis.Windows.DirectDirichlet
namespace Disk.PrimeRadius

def series (α c : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  ofScalars ℂ (fun k => (primeSum α c 0 k : ℂ) - (c:ℂ))

/-- The same logarithmic derivative calculation as in Ordinary.weighted. -/
theorem ordinary_value {z : ℂ} (hz : 1 < z.re) :
    -logDeriv riemannZeta z = 1/(z-1) - regular z := by
  have hn : z ≠ 1 := by intro h; simp [h] at hz
  have hζ := riemannZeta_ne_zero_of_one_le_re hz.le
  have he : riemannZeta₁ =ᶠ[𝓝 z] fun s => (s-1)*riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hn] with s (hs : s ≠ 1)
    rw [riemannZeta_eq_inv_sub_mul hs,mul_inv_cancel_left₀ (sub_ne_zero.mpr hs)]
  rw [regular_eq (count_zero.mp ((count_away hn).mpr hζ)),
    show logDeriv riemannZeta₁ z = logDeriv (fun s => (s-1)*riemannZeta s) z by
      rw [logDeriv_apply,logDeriv_apply,he.deriv_eq,he.self_of_nhds],
    logDeriv_fun_mul (f:=fun w => w-1) (g:=riemannZeta) z (sub_ne_zero.mpr hn) hζ
      (by fun_prop) (differentiableAt_riemannZeta hn),
    show logDeriv (fun w => w-1) z = 1/(z-1) by
      rw [logDeriv_apply,deriv_sub_const,deriv_id'']]
  ring

def reduced (s : ℂ) :=
  -regular s + regular (2*s) - LSeries oddCorrection s - 1/(2*s-1)

def mult (s : ℂ) : ℂ := count s + if 2*s = 1 then (1/2:ℂ) else 0

theorem regular_reduced {s : ℂ} (hs : 1/2 ≤ s.re) :
    AnalyticAt ℂ (fun w => reduced w + mult s/(w-s)) s := by
  have h2 : 1 ≤ (2*s).re := by simp; linarith
  have hn : count (2*s) = 0 := by
    by_cases j : 2*s = 1
    · rw [j,count_zero,riemannZeta₁_one]; exact one_ne_zero
    exact (count_away j).mpr (riemannZeta_ne_zero_of_one_le_re h2)
  have hb : AnalyticAt ℂ regular (2*s) := by simpa [hn] using analytic_regular (2*s)
  have he := LSeries_analyticOnNhd oddCorrection s (odd_abscissa.trans_lt
    (EReal.coe_lt_coe_iff.mpr (by linarith : 1/3 < s.re)))
  have hc := (((analytic_regular s).neg).add
    (hb.comp (show AnalyticAt ℂ (fun w : ℂ => 2*w) s by fun_prop))).sub he
  by_cases j : 2*s = 1
  · apply hc.congr
    refine Eventually.of_forall fun w => ?_
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply,Function.comp_apply,reduced,mult,ite_eq_left j,
      show 2*w-1=2*(w-s) by linear_combination j, div_mul_eq_div_div]
    ring
  · have ht : AnalyticAt ℂ (fun w : ℂ => 1/(2*w-1)) s := by
      fun_prop (disch := exact sub_ne_zero.mpr j)
    apply (hc.sub ht).congr
    refine Eventually.of_forall fun w => ?_
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply,Function.comp_apply,reduced,mult,ite_eq_right j]
    ring

theorem mult_zero {s : ℂ} (hs : 1/2 < s.re) (hz : riemannZeta s ≠ 0) : mult s = 0 := by
  have h : count s = 0 := by
    by_cases j : s = 1
    · rw [j,count_zero,riemannZeta₁_one]; exact one_ne_zero
    exact (count_away j).mpr hz
  have hn : 2*s ≠ 1 := by
    intro eq
    have hh := congrArg Complex.re eq
    simp at hh
    linarith
  simp [mult,h,hn]

theorem mult_nonzero {s : ℂ} (hs : 2*s = 1 ∨ riemannZeta s = 0) : mult s ≠ 0 := by
  by_cases h : 2*s = 1
  · simp only [mult,ite_eq_left h]
    intro he
    have e := congrArg Complex.re he
    simp at e
    linarith [Nat.cast_nonneg (α:=ℝ) (count s)]
  · have hn : s ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero (hs.resolve_left h)
    have hh : count s ≠ 0 := by rw [Ne,count_away hn]; exact not_not.mpr (hs.resolve_left h)
    simp [mult,h,hh]

def continued (α c : ℝ) (z : ℂ) :=
  weight α c 0 z * (α:ℂ) * reduced (arg α z) - dslope (weight α c 0) 1 z

def removed (α c : ℝ) (a z : ℂ) :=
  weight α c 0 z * (α:ℂ) * (reduced (arg α z) +
    mult (arg α a)/(arg α z - arg α a)) - dslope (weight α c 0) 1 z

theorem continued_series {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun k => ((primeSum α c 0 k : ℂ) - (c:ℂ))*z^k) (continued α c z) := by
  have hs : 1 < (arg α z).re := by
    simp only [arg,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    have hx := (Complex.re_le_norm z).trans_lt hz
    linarith [mul_neg_of_pos_of_neg ha (sub_neg.mpr hx)]
  obtain ⟨D⟩ := primeExtension_exists
  have hd := (D.series _ hs).unique (exact_sum hs)
  have h2 : 1 < (2 * arg α z).re := by simp; linarith
  have eq : reduced (arg α z) = adjusted D (arg α z) := by
    rw [reduced,adjusted,hd,ordinary_value hs,split_correction (by linarith : 1/2 < (arg α z).re),
      ordinary_value h2]
    ring
  have h1 : z ≠ 1 := by rintro rfl; simp at hz
  have hm : expo α 0 z * ((1-expo α c z)/(1-z)) = weight α c 0 z * (α:ℂ) := by
    rw [weight_eq _ _ _ h1, mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
  have e := primeGenerator D ha hc (le_refl 0) hz
  change HasSum _ (expo α 0 z * ((1-expo α c z)/(1-z)) * D.value (arg α z) -
    (c:ℂ)/(1-z)) at e
  rw [hm] at e
  convert e using 1
  rw [continued,eq,dslope_of_ne _ h1,slope_def_field,weight_one ha]
  have hp : (α:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  simp only [adjusted,show arg α z - 1 = -(α:ℂ)*(z-1) by unfold arg; ring]
  field_simp
  ring

theorem analytic_removed {α : ℝ} {a : ℂ} (c : ℝ)
    (right : 1/2 ≤ (arg α a).re) : AnalyticAt ℂ (removed α c a) a := by
  have f := (regular_reduced right).comp
    (show AnalyticAt ℂ (arg α) a by unfold arg; fun_prop)
  exact ((((weight_diff α c 0).analyticAt a).mul analyticAt_const).mul f).sub
    ((entire_slope (weight_diff α c 0) 1).analyticAt a)

theorem analytic_continued {α : ℝ} {a : ℂ} (c : ℝ)
    (right : 1/2 < (arg α a).re) (hz : riemannZeta (arg α a) ≠ 0) :
    AnalyticAt ℂ (continued α c) a := by
  apply (analytic_removed c right.le).congr
  exact Eventually.of_forall fun z => by simp [removed,continued,mult_zero right hz]

theorem multiplied {α : ℝ} (c : ℝ) (ha : 0 < α) {a z : ℂ} (hne : z ≠ a) :
    (z-a)*(continued α c z - removed α c a z) = weight α c 0 z * mult (arg α a) := by
  have hp := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [continued,removed,show arg α z - arg α a = -(α:ℂ)*(z-a) by unfold arg; ring]
  field_simp
  ring

end Disk.PrimeRadius
