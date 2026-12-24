-- Adapted from PrimeZetaPoles and PrimePoleGrowth for the corrected series. See NOTICE.
import Supplement.Recovery.RecoverySeries

/-! Subtract all pole terms on the nearest circle. The bound on the
remaining series is uniform in every nonnegative translation. -/
noncomputable section
open scoped ComplexConjugate Topology
open Filter Disk.PrimePoles Disk.PrimeRadius Metric OAI.NumberTheory.ExtendedRiemannHypothesis.Primes Ordinary
namespace Disk.Recovery
open private weight_growth slope_growth from RH.Analysis.Poles.PrimePoleGrowth
variable {α c u R : ℝ} {S : Finset ℂ} {a z : ℂ}

def part (α : ℝ) (S : Finset ℂ) (z : ℂ) :=
  smooth (arg α z) - ∑ b ∈ S, order α b / (α:ℂ) / (z-b)

def restValue (α c u : ℝ) (S : Finset ℂ) (z : ℂ) :=
  weight α c u z * (α:ℂ) * part α S z +
    (∑ b ∈ S, order α b * dslope (weight α c u) b z) +
    dslope (weight α c u) (wall α : ℂ) z / 2 - dslope (weight α c u) 1 z

structure Region (α R : ℝ) (S : Finset ℂ) : Prop where
  ha : 0 < α
  wide : wall α < R
  top : R < outer α
  gap : ∀ b ∈ S, 1 < ‖b‖ ∧ ‖b‖ < R
  cover : ∀ z, ‖z‖ ≤ R → riemannZeta (arg α z) = 0 → z ∈ S

theorem Region.regular (h : Region α R S) (rh : RiemannHypothesis)
    (hz : ‖z‖ ≤ R) : AnalyticAt ℂ (part α S) z := by
  classical
  have at_z := regular_site rh h.ha (hz.trans_lt h.top)
  let f (b w : ℂ) := order α b / (α:ℂ) / (w-b)
  have other (s : Finset ℂ) (n : z ∉ s) :
      AnalyticAt ℂ (fun w => ∑ b ∈ s, f b w) z := by
    apply Finset.analyticAt_fun_sum s (f:=f)
    intro b hb
    exact analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr (show z ≠ b from fun e => n (e.symm ▸ hb)))
  by_cases hzS : z ∈ S
  · apply (at_z.sub (other (S.erase z) (Finset.notMem_erase _ _))).congr
    filter_upwards with w
    change smooth (arg α w) - f z w - ∑ b ∈ S.erase z, f b w =
      smooth (arg α w) - ∑ b ∈ S, f b w
    rw [sub_sub,Finset.add_sum_erase S (fun b => f b w) hzS]
  have no := no_root (fun e => hzS (h.cover z hz e))
  simp only [no,zero_div,sub_zero] at at_z
  exact at_z.sub (other S hzS)

lemma Region.rest_regular (h : Region α R S) (rh : RiemannHypothesis)
    (c u : ℝ) (z : ℂ) (hz : ‖z‖ ≤ R) : AnalyticAt ℂ (restValue α c u S) z := by
  have hd p := (entire_slope (weight_diff α c u) p).analyticAt z
  apply AnalyticAt.sub _ (hd 1)
  apply AnalyticAt.add _ (hd (wall α:ℂ)).div_const
  apply AnalyticAt.add ((((weight_diff α c u).analyticAt z).mul analyticAt_const).mul (h.regular rh hz))
  exact Finset.analyticAt_fun_sum S
    (f:=fun b w => order α b * dslope (weight α c u) b w)
    (fun b _ => analyticAt_const.mul (hd b))

def remainder (α c u : ℝ) (S : Finset ℂ) (k : ℕ) :=
  (coeff α c u k:ℂ) - ∑ b ∈ S, poleTerm α c u b k

theorem Region.rest_series (h : Region α R S) (hc : 0 < c) (hu : 0 ≤ u)
    (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun k => remainder α c u S k*z^k) (restValue α c u S z) := by
  have parts : HasSum (fun k : ℕ => ∑ b ∈ S, poleTerm α c u b k * z^k)
      (∑ b ∈ S, PrimePoles.residue α c u b / (z-b)) := by
    exact hasSum_sum (f:=fun b (k : ℕ) => poleTerm α c u b k * z^k)
      (a:=fun b => PrimePoles.residue α c u b / (z-b))
      (fun b hb => Poles.simple_series (hz.trans (h.gap b hb).1) _)
  have eq : restValue α c u S z =
      seriesValue α c u z - ∑ b ∈ S, PrimePoles.residue α c u b / (z-b) := by
    have same : ∑ b ∈ S, order α b * dslope (weight α c u) b z =
        weight α c u z * (α:ℂ) * (∑ b ∈ S, order α b / (α:ℂ) / (z-b)) -
          ∑ b ∈ S, PrimePoles.residue α c u b / (z-b) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      have ne := ne_of_apply_ne (‖·‖) (hz.trans (h.gap b hb).1).ne
      have ha := Complex.ofReal_ne_zero.mpr h.ha.ne'
      rw [dslope_of_ne _ ne,slope_def_field,PrimePoles.residue]
      have hh := sub_ne_zero.mpr ne
      field_simp
    unfold restValue seriesValue part
    rw [same]
    ring
  rw [eq]
  exact ((series h.ha hc hu hz).sub parts).congr_fun (by
    intro n
    simp only [remainder,sub_mul,Finset.sum_mul])

theorem Region.estimate (h : Region α R S) (rh : RiemannHypothesis) (hc : 0 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u → ∀ k : ℕ,
      ‖remainder α c u S k‖ ≤ M*Real.exp (α*(R-1)*u)/R^k := by
  have compact := isCompact_sphere (0:ℂ) R
  obtain ⟨N,hN⟩ := compact.exists_bound_of_continuousOn (weight_diff α c 0).continuous.continuousOn
  have hu : ContinuousOn (part α S) (sphere 0 R) := by
    intro z hz
    have hn : ‖z‖ = R := by simpa using hz
    exact (h.regular rh hn.le).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn hu
  let L := fun x : ℂ => (N + ‖weight α c 0 x‖)/(R-‖x‖)
  let M := N*‖(α:ℂ)‖*B + (∑ b ∈ S, ‖order α b‖*L b) + L (wall α)/2 + L 1
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro u hpos k
  have hr := (wall_gt h.ha).trans h.wide
  apply Poles.cauchy_bound hr (h.rest_regular rh c u) _ (h.rest_series hc hpos) k
  intro z hz
  have mem : z ∈ sphere (0:ℂ) R := by simpa using hz
  have hh := hN z mem
  let E := Real.exp (α*(R-1)*u)
  have hn : 0 ≤ N := (norm_nonneg _).trans hh
  have h₁ : ‖weight α c u z‖ ≤ N*E := (weight_growth h.ha c hpos hz.le).trans
    (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
  have h₂ (x : ℂ) (hx : ‖x‖ < R) :
      ‖dslope (weight α c u) x z‖ ≤ L x*E := slope_growth h.ha c hpos hz hx hh
  have h₃ : ‖part α S z‖ ≤ B := hB z mem
  have h₄ := h₂ 1 (by rw [norm_one];exact hr)
  have h₅ :
      ‖∑ b ∈ S, order α b * dslope (weight α c u) b z‖ ≤
      (∑ b ∈ S, ‖order α b‖*L b)*E := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₂ b (h.gap b hb).2) (norm_nonneg _)
  have h₆ : ‖dslope (weight α c u) (wall α:ℂ) z/2‖ ≤ L (wall α)*E/2 := by
    rw [norm_div,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (h₂ _ ((wall_norm h.ha).trans_lt h.wide)) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) M) (Real.exp_pos _).le)
  unfold restValue
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  apply (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans
  have hw : ‖weight α c u z * (α:ℂ) * part α S z‖ ≤ N*E*‖(α:ℂ)‖*B := by
    simp only [norm_mul]
    have he : 0 ≤ E := (Real.exp_pos _).le
    gcongr
  apply (add_le_add (add_le_add (add_le_add hw h₅) h₆) h₄).trans
  exact le_of_eq (by unfold M E; ring)

end Disk.Recovery
end
