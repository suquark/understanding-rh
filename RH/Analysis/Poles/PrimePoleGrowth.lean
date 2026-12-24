-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Analysis.Poles.PrimePoleWindow

/-! A bound on the outer circle that is uniform in the translation u. -/
open Metric
open scoped ComplexConjugate
noncomputable section
namespace Disk.PrimePoles

variable {α c u R : ℝ} {a : ℂ}

lemma weight_shift (α c u : ℝ) (z : ℂ) :
    weight α c u z = expo α u z * weight α c 0 z := by
  simp [weight,show expo α 0 z = 1 by simp [expo]]

private lemma weight_growth (hα : 0 < α) (c : ℝ) (hu : 0 ≤ u)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖weight α c u z‖ ≤ ‖weight α c 0 z‖ * Real.exp (α*(R-1)*u) := by
  rw [weight_shift α c u, norm_mul,expo_norm,mul_comm]
  gcongr
  exact (Complex.re_le_norm z).trans hz

private lemma slope_growth (hα : 0 < α) (c : ℝ) (hu : 0 ≤ u)
    {z x : ℂ} (hz : ‖z‖ = R) (hx : ‖x‖ < R)
    {N : ℝ} (hn : ‖weight α c 0 z‖ ≤ N) :
    ‖dslope (weight α c u) x z‖ ≤
      (N + ‖weight α c 0 x‖)/(R - ‖x‖) * Real.exp (α*(R-1)*u) := by
  have hne : z ≠ x := by rintro rfl;exact (lt_irrefl _) (hz ▸ hx)
  have hb : R - ‖x‖ ≤ ‖z-x‖ := hz ▸ norm_sub_norm_le z x
  rw [dslope_of_ne _ hne,slope_def_field,norm_div, div_mul_eq_mul_div]
  have hnz := weight_growth hα c hu hz.le
  have hnx := weight_growth hα c hu hx.le
  apply div_le_div₀ _ _ (sub_pos.mpr hx) hb
  · have : 0 ≤ N := (norm_nonneg _).trans hn
    positivity
  · apply (norm_sub_le _ _).trans
    rw [add_mul]
    exact add_le_add (hnz.trans (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)) hnx

lemma Pair.uniform_rest (h : Pair α a R) {S : Finset ℂ} (H : FirstCircle α a R S)
    (D : PrimeExtension) (c : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : ℝ), 0 ≤ u → ∀ z : ℂ, ‖z‖ = R →
      ‖rest D α c u S z‖ ≤ M * Real.exp (α*(R-1)*u) := by
  have hc := isCompact_sphere (0:ℂ) R
  obtain ⟨N,hN⟩ := hc.exists_bound_of_continuousOn (weight_diff α c 0).continuous.continuousOn
  have hu : ContinuousOn (analyticPart D α S) (sphere 0 R) := by
    intro z hz
    have hn : ‖z‖ = R := by simpa using hz
    exact (h.analytic H D hn.le).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hu
  let L := fun x : ℂ => (N + ‖weight α c 0 x‖)/(R-‖x‖)
  let M := N*‖(α:ℂ)‖*B + (∑ b ∈ S, ‖order α b‖*L b) + L 1
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro u hpos z hz
  have mem : z ∈ sphere (0:ℂ) R := by simpa using hz
  have hh := hN z mem
  let E := Real.exp (α*(R-1)*u)
  have hn : 0 ≤ N := (norm_nonneg _).trans hh
  have h₁ : ‖weight α c u z‖ ≤ N*E := (weight_growth h.positive c hpos hz.le).trans
    (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
  have h₂ (x : ℂ) (hx : ‖x‖ < R) :
      ‖dslope (weight α c u) x z‖ ≤ L x*E := slope_growth h.positive c hpos hz hx hh
  have h₃ : ‖analyticPart D α S z‖ ≤ B := hB z mem
  have h₄ := h₂ 1 (by rw [norm_one];exact h.outer.trans h.gap)
  have h₅ :
      ‖∑ b ∈ S, order α b * dslope (weight α c u) b z‖ ≤
      (∑ b ∈ S, ‖order α b‖*L b)*E := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₂ b ((H.norm b hb).trans_lt h.gap)) (norm_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) M) (Real.exp_pos _).le)
  unfold rest
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  have main : ‖weight α c u z * (α:ℂ) * analyticPart D α S z‖ ≤ N*E*‖(α:ℂ)‖*B := by
    simp only [norm_mul]
    have he : 0 ≤ E := (Real.exp_pos _).le
    gcongr
  apply (add_le_add (add_le_add main h₅) h₄).trans
  exact le_of_eq (by unfold M; ring)

end Disk.PrimePoles
