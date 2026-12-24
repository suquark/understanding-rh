import RH.Analysis.Poles.PrimeContinuation
import RH.Analysis.Poles.NearestEstimate

/-! Compute the actual distance without RH or an arithmetic hypothesis. -/
noncomputable section
open Disk Disk.PrimePoles Filter Metric Set FormalMultilinearSeries
open scoped NNReal ENNReal Topology
namespace Disk.PrimeRadius

theorem right_of_inside {α : ℝ} (ha : 0 < α) {z : ℂ}
    (hz : ‖z‖ < 1 + 1 / (2*α)) : 1/2 < (arg α z).re := by
  have he : (z.re - 1) * (2 * α) < 1 := by
    apply (lt_div_iff₀ (by positivity)).mp
    linarith [Complex.re_le_norm z]
  simp only [arg,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  linarith

theorem radius_of_clear {α c r : ℝ} (ha : 0 < α) (hc : 0 ≤ c) (hr : 1 < r)
    (top : r ≤ 1 + 1 / (2 * α))
    (clear : ∀ z : ℂ, ‖z‖ < r → riemannZeta (arg α z) ≠ 0) :
    ENNReal.ofReal r ≤ (series α c).radius := by
  by_contra! bad
  have big : max (series α c).radius 1 < ENNReal.ofReal r :=
    max_lt bad (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr)).mpr hr)
  obtain ⟨R,hR,lo,hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp big
  obtain ⟨below,above⟩ := max_lt_iff.mp lo
  have R1 : 1 < R := by
    rw [← ENNReal.ofReal_one] at above
    exact ((ENNReal.ofReal_lt_ofReal_iff').mp above).1
  have Rr : R < r := (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr)).mp hi
  have an (z : ℂ) (hz : ‖z‖ ≤ R) : AnalyticAt ℂ (continued α c) z :=
    analytic_continued c (right_of_inside ha ((hz.trans_lt Rr).trans_le top)) (clear z (hz.trans_lt Rr))
  have ct : ContinuousOn (continued α c) (sphere 0 R) := by
    intro z hz
    have hn : ‖z‖ = R := by simpa using hz
    exact (an z hn.le).continuousAt.continuousWithinAt
  obtain ⟨M,hm⟩ := (isCompact_sphere (0:ℂ) R).exists_bound_of_continuousOn ct
  apply below.not_ge
  change ((R.toNNReal : ℝ≥0∞) ≤ (series α c).radius)
  apply (series α c).le_radius_of_bound M
  intro k
  have b := Poles.cauchy_bound R1 an (fun z hz => hm z (by simpa using hz))
    (fun z hz => continued_series ha hc hz) k
  rw [series, ofScalars_norm, Real.coe_toNNReal _ hR]
  exact (le_div_iff₀ (by positivity)).mp b

theorem right_closed {α : ℝ} (ha : 0 < α) {z : ℂ}
    (hz : ‖z‖ ≤ 1 + 1 / (2*α)) : 1/2 ≤ (arg α z).re := by
  have he : (z.re - 1) * (2 * α) ≤ 1 := by
    apply (le_div_iff₀ (by positivity)).mp
    linarith [Complex.re_le_norm z]
  simp only [arg,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  linarith

theorem radius_upper {α c : ℝ} {a : ℂ} (ha : 0 < α) (hc : 0 < c)
    (outside : 1 < a.re) (top : ‖a‖ ≤ 1 + 1 / (2 * α))
    (pole : 2*(arg α a) = 1 ∨ riemannZeta (arg α a) = 0)
    (clear : ∀ z : ℂ, ‖z‖ < ‖a‖ → riemannZeta (arg α z) ≠ 0) :
    (series α c).radius ≤ ENNReal.ofReal ‖a‖ := by
  by_contra! more
  have hp : 0 < ‖a‖ := zero_lt_one.trans (outside.trans_le (Complex.re_le_norm _))
  have disk (z : ℂ) (hz : ‖z‖ ≤ ‖a‖) : AnalyticAt ℂ (series α c).sum z := by
    apply FormalMultilinearSeries.analyticOnNhd
    rw [mem_eball,edist_dist,dist_zero_right]
    exact (ENNReal.ofReal_le_ofReal hz).trans_lt more
  let U := ball (0:ℂ) ‖a‖
  have inside {z : ℂ} (hz : z ∈ U) : ‖z‖ < ‖a‖ := by simpa [U] using hz
  have lhs : AnalyticOnNhd ℂ (series α c).sum U := fun z hz => disk z (inside hz).le
  have rhs : AnalyticOnNhd ℂ (continued α c) U := fun z hz =>
    analytic_continued c (right_of_inside ha ((inside hz).trans_le top)) (clear z (inside hz))
  have match0 : (series α c).sum =ᶠ[𝓝 0] continued α c := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    simp only [series,FormalMultilinearSeries.sum,ofScalars_apply_eq,smul_eq_mul]
    exact (continued_series ha hc.le hz').tsum_eq
  have eq : EqOn (series α c).sum (continued α c) U :=
    lhs.eqOn_of_preconnected_of_eventuallyEq rhs (convex_ball (0:ℂ) ‖a‖).isPreconnected
      (mem_ball_self hp) match0
  have cl : a ∈ closure U := by
    rw [show U = ball (0:ℂ) ‖a‖ from rfl,closure_ball _ hp.ne']
    simp
  have : NeBot (𝓝[U] a) := mem_closure_iff_nhdsWithin_neBot.mp cl
  let f (z : ℂ) := (z-a)*((series α c).sum z - removed α c a z)
  let g (z : ℂ) := weight α c 0 z * mult (arg α a)
  have cf : ContinuousAt f a := (continuousAt_id.sub continuousAt_const).mul
    ((disk a le_rfl).continuousAt.sub (analytic_removed c (right_closed ha top)).continuousAt)
  have cg : ContinuousAt g a := (weight_diff α c 0).continuous.continuousAt.mul continuousAt_const
  have event : f =ᶠ[𝓝[U] a] g := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hd : z ≠ a := fun e => (inside hz).ne (congrArg (fun w : ℂ => ‖w‖) e)
    unfold f g
    rw [eq hz]
    exact multiplied c ha hd
  have ev : f a = g a := tendsto_nhds_unique
    (cf.continuousWithinAt.tendsto.congr' event) cg.continuousWithinAt.tendsto
  have ng : g a ≠ 0 := mul_ne_zero (weight_ne ha hc outside) (mult_nonzero pole)
  exact ng (by rw [← ev]; simp [f])

def Eligible (s : ℂ) : Prop :=
  s = 1/2 ∨ (riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1)

theorem point_half {α : ℝ} (ha : 0 < α) :
    point α (1/2) = ((1 + 1/(2*α):ℝ):ℂ) := by
  have h := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold point
  push_cast
  field_simp
  ring

theorem radius_witness {α c : ℝ} (ha : 0 < α) (hc : 0 < c) :
    ∃ s : ℂ, Eligible s ∧ 1 < ‖point α s‖ ∧ ‖point α s‖ ≤ 1 + 1/(2*α) ∧
      (∀ t : ℂ, riemannZeta t = 0 → ‖point α s‖ ≤ ‖point α t‖) ∧
      (series α c).radius = ENNReal.ofReal ‖point α s‖ := by
  classical
  obtain ⟨Z,mem⟩ := bounded_zeros (2*α+4)
  let W := insert (1/2:ℂ) Z
  have first : (1/2:ℂ) ∈ W := Finset.mem_insert_self _ _
  obtain ⟨s,hs,least⟩ := W.exists_min_image (fun s => ‖point α s‖) ⟨_,first⟩
  have top : ‖point α s‖ ≤ 1 + 1/(2*α) := by
    have hh := least _ first
    rw [point_half ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)] at hh
    exact hh
  have hw : 1 + 1 / (2 * α) < 1 + 1 / α :=
    add_lt_add_right (one_div_lt_one_div_of_lt ha (by linarith)) _
  have minzero (t : ℂ) (hz : riemannZeta t = 0) : ‖point α s‖ ≤ ‖point α t‖ := by
    by_contra! h
    have bound := disk_bound ha (le_add_of_nonneg_right zero_le_one)
      (h.trans (top.trans_lt hw)).le
    rw [restore ha] at bound
    exact h.not_ge (least t (Finset.mem_insert_of_mem ((mem t).mpr ⟨bound,hz⟩)))
  have clear (z : ℂ) (h : ‖z‖ < ‖point α s‖) : riemannZeta (arg α z) ≠ 0 := by
    intro he
    have g := minzero _ he
    unfold arg at g
    rw [recover ha] at g
    exact h.not_ge g
  have transfer : arg α (point α s) = s := restore ha s
  have good : Eligible s ∧ 1 < (point α s).re ∧
      (2*(arg α (point α s)) = 1 ∨ riemannZeta (arg α (point α s)) = 0) := by
    rw [transfer]
    rcases Finset.mem_insert.mp hs with e|e
    · subst s
      refine ⟨Or.inl rfl,?_,Or.inl (by norm_num)⟩
      rw [point_half ha,Complex.ofReal_re]
      exact lt_add_of_pos_right _ (by positivity)
    · have he := ((mem _).mp e).2
      have sr := right_closed ha top
      rw [transfer] at sr
      have su : s.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h he
      have h := inside_zero ha (top.trans_lt hw) (by rw [restore ha]; exact he)
      exact ⟨Or.inr ⟨he,by linarith,su⟩,h.1,Or.inr he⟩
  obtain ⟨elig,out,pole⟩ := good
  have outer := out.trans_le (Complex.re_le_norm _)
  exact ⟨s,elig,outer,top,minzero,(radius_upper ha hc out top pole clear).antisymm
    (radius_of_clear ha hc.le outer top clear)⟩

end Disk.PrimeRadius
