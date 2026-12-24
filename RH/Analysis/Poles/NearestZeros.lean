-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import Mathlib.NumberTheory.LSeries.RiemannZeta
import RH.Analysis.Windows.RiemannReal
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open scoped ComplexConjugate
open OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Disk

/-- Remove the pole first. The resulting entire function takes value one at 1.
The isolated-zero property on the whole plane applies to any closed disk. -/
theorem bounded_zeros (T : ℝ) :
    ∃ Z : Finset ℂ, ∀ s : ℂ, s ∈ Z ↔ ‖s‖ ≤ T ∧ riemannZeta s = 0 := by
  classical
  have ha : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have hd := (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
    (fun hz => one_ne_zero <| riemannZeta₁_one.symm.trans (hz (Set.mem_univ 1)))
  have fin : {s : ℂ | ‖s‖ ≤ T ∧ riemannZeta s = 0}.Finite := by
    refine ((isCompact_closedBall (0:ℂ) T).finite_sdiff_of_mem_codiscreteWithin
      (Filter.eventually_iff.mp <| hd.filter_mono
        (Filter.codiscreteWithin_mono (Set.subset_univ _)))).subset ?_
    rintro s ⟨hs,hz⟩
    refine ⟨by simpa [Metric.mem_closedBall] using hs, ?_⟩
    intro h
    change riemannZeta₁ s ≠ 0 at h
    have hn : s ≠ 1 := by intro e; rw [e] at hz; exact riemannZeta_one_ne_zero hz
    rw [riemannZeta_eq_inv_sub_mul hn] at hz
    exact (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hn)) h) hz
  exact ⟨fin.toFinset, fun _ => Set.Finite.mem_toFinset fin⟩

/-- Inverse coordinate to z ↦ 1 − α(z − 1). -/
def point (α : ℝ) (s : ℂ) : ℂ := 1 + (1 - s) / (α:ℂ)

theorem restore {α : ℝ} (hp : 0 < α) (s : ℂ) :
    1 - (α:ℂ) * (point α s - 1) = s := by
  have hn : (α:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [point,add_sub_cancel_left,mul_div_cancel₀ _ hn,sub_sub_cancel]

theorem recover {α : ℝ} (hp : 0 < α) (z : ℂ) :
    point α (1 - (α:ℂ) * (z - 1)) = z := by
  have hn : (α:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [point,sub_sub_cancel,mul_div_cancel_left₀ _ hn,add_sub_cancel]

theorem squared {α : ℝ} (hp : 0 < α) (s : ℂ) :
    (α * ‖point α s‖) ^ 2 =
      α ^ 2 + 2 * α * (1 - s.re) + ((1 - s.re) ^ 2 + s.im ^ 2) := by
  have eq : (α:ℂ) * point α s = (α:ℂ) + (1 - s) := by
    have hn : (α:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [point,mul_add,mul_one,mul_div_cancel₀ _ hn]
  have e := congrArg (fun w : ℂ => ‖w‖) eq
  simp only [norm_mul,Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at e
  rw [e,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- All points inside the test circle, with α ≤ A+1, use this fixed finite list. -/
theorem disk_bound {α A : ℝ} (hp : 0 < α) (ha : α ≤ A + 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1 + 1 / α) :
    ‖1 - (α:ℂ) * (z - 1)‖ ≤ 2 * A + 4 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,norm_one]
  have h : ‖z - 1‖ ≤ (1 + 1/α) + 1 := by
    simpa only [norm_one] using (norm_sub_le z 1).trans (add_le_add_left hz ‖(1:ℂ)‖)
  have hm := mul_le_mul_of_nonneg_left h hp.le
  have hc : α * (1/α) = 1 := mul_div_cancel₀ 1 hp.ne'
  linarith only [hm,ha,hc]

end Disk
