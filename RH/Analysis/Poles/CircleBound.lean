import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.OfScalars

/-! Cauchy's coefficient bound from a local series identity. -/
open Metric FormalMultilinearSeries
noncomputable section
namespace Disk.Poles

private lemma local_series {f : ℂ → ℂ} {v : ℕ → ℂ}
    (h : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => v n * z^n) (f z)) :
    HasFPowerSeriesAt f (ofScalars ℂ v) 0 := by
  let r : NNReal := 1/2
  have hr : (r:ℝ) < 1 := by norm_num [r]
  have hnr : ‖((r:ℝ) : ℂ)‖ < 1 := by simpa using hr
  refine ⟨(r:ENNReal), ?_, by norm_num [r], ?_⟩
  · apply le_radius_of_summable
    simpa only [ofScalars_norm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg r.coe_nonneg] using (h _ hnr).summable.norm
  intro z hz
  rw [eball_coe,mem_ball_iff_norm,sub_zero] at hz
  simpa only [ofScalars_apply_eq,smul_eq_mul,zero_add] using h z (hz.trans hr)

theorem cauchy_bound {R M : ℝ} (hr : 1 < R) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ ≤ R → AnalyticAt ℂ f z)
    (hm : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ M)
    {v : ℕ → ℂ}
    (hv : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => v n * z^n) (f z))
    (k : ℕ) : ‖v k‖ ≤ M / R^k := by
  have hr0 : 0 < R := zero_lt_one.trans hr
  have hd : DifferentiableOn ℂ f (closedBall 0 R) := by
    intro z hz
    rw [mem_closedBall_iff_norm,sub_zero] at hz
    exact (hf z hz).differentiableAt.differentiableWithinAt
  let t := fun n : ℕ => (n.factorial:ℂ)⁻¹ * iteratedDeriv n f 0
  have ht : HasFPowerSeriesAt f (ofScalars ℂ t) 0 := by
    apply local_series
    intro z hz
    have hz' : z ∈ ball (0:ℂ) R := by simpa using hz.trans hr
    convert Complex.hasSum_taylorSeries_on_ball (hd.mono ball_subset_closedBall) hz' using 1
    funext n
    simp only [t, sub_zero, smul_eq_mul]
    ring
  have eq : v = t := ofScalars_series_injective ℂ ℂ
    ((local_series hv).eq_formalMultilinearSeries ht)
  rw [eq]
  have hdc : DiffContOnCl ℂ f (ball 0 R) :=
    DifferentiableOn.diffContOnCl (hd.mono closure_ball_subset_closedBall)
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    k hr0 hdc (fun z hz => hm z (by simpa using hz))
  simp only [t,norm_mul,norm_inv,Complex.norm_natCast]
  rw [inv_mul_le_iff₀ (by positivity), ← mul_div_assoc]
  exact hc

lemma simple_series {a z : ℂ} (h : ‖z‖ < ‖a‖) (C : ℂ) :
    HasSum (fun k : ℕ => (-C/a) / a^k * z^k) (C / (z-a)) := by
  have h0 := lt_of_le_of_lt (norm_nonneg _) h
  have ha := norm_pos_iff.mp h0
  have hza : z ≠ a := by rintro rfl; exact lt_irrefl _ h
  have hlt : ‖z/a‖ < 1 := by rw [norm_div, div_lt_one h0]; exact h
  convert (hasSum_geometric_of_norm_lt_one hlt).mul_left (-C / a) using 1
  · funext k
    rw [div_pow]
    ring
  · rw [← div_eq_mul_inv, show 1 - z/a = -(z-a)/a by field_simp; ring,
      div_div_div_cancel_right₀ ha, neg_div_neg_eq]
end Disk.Poles
