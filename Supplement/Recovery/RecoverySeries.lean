import Supplement.Recovery.RecoveryRegular

/-! The coefficient correction and the principal parts belong to the same series. -/
noncomputable section
open scoped ComplexConjugate Topology
open Filter Disk.PrimePoles Disk.PrimeRadius Metric OAI.NumberTheory.ExtendedRiemannHypothesis.Primes Ordinary
namespace Disk.Recovery

variable {α c u : ℝ} {a z : ℂ}

def coeff (α c u : ℝ) (k : ℕ) :=
  primeSum α c u k - c + (Real.exp (c/2)-1)*Real.exp (u/2)/(wall α)^(k+1)

lemma half_eval (ha : 0 < α) (u : ℝ) :
    expo α u (wall α) = (Real.exp (u/2):ℂ) := by
  have pos := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [expo,Complex.ofReal_exp]
  congr 1
  unfold wall
  push_cast
  field_simp
  ring

lemma square_residue (ha : 0 < α) (c u : ℝ) :
    weight α c u (wall α) / 2 = ((Real.exp (c/2)-1)*Real.exp (u/2):ℝ) := by
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  have ne := ne_one ((wall_gt ha).trans_eq (wall_norm ha).symm)
  rw [weight_eq _ _ _ ne,half_eval ha,half_eval ha]
  unfold wall
  push_cast
  field_simp
  ring

lemma identity (ha : 0 < α) (c u : ℝ) (hz : ‖z‖ < 1) (D : PrimeExtension) :
    expo α u z * ((1-expo α c z)/(1-z)) * D.value (arg α z) - (c:ℂ)/(1-z) -
      (weight α c u (wall α) / 2)/(z-wall α) = seriesValue α c u z := by
  have hs : 1 < (arg α z).re := by
    simp only [arg,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    have hx := (Complex.re_le_norm z).trans_lt hz
    linarith [mul_neg_of_pos_of_neg ha (sub_neg.mpr hx)]
  have hd := (D.series _ hs).unique (exact_sum hs)
  have h2 : 1 < (2 * arg α z).re := by simp; linarith
  have eq : smooth (arg α z) = D.value (arg α z) - 1/(arg α z - 1) + 1/(2*arg α z - 1) := by
    rw [smooth,hd,ordinary_value hs,split_correction (by linarith : 1/2 < (arg α z).re),
      ordinary_value h2]
    ring
  have h1 : z ≠ 1 := by rintro rfl; simp at hz
  have h0 : z ≠ (wall α : ℂ) := ne_of_apply_ne (‖·‖)
    (hz.trans ((wall_gt ha).trans_eq (wall_norm ha).symm)).ne
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  have hm : expo α u z * ((1-expo α c z)/(1-z)) = weight α c u z * (α:ℂ) := by
    rw [weight_eq _ _ _ h1, mul_assoc,div_mul_cancel₀ _ hn]
  have main : 2*arg α z - 1 = -2*(α:ℂ)*(z-wall α) := by
    unfold arg wall
    push_cast
    field_simp
    ring
  rw [hm,seriesValue,eq,dslope_of_ne _ h1,dslope_of_ne _ h0,slope_def_field,slope_def_field,
    weight_one ha,main,show arg α z-1 = -(α:ℂ)*(z-1) by unfold arg; ring]
  have nn := sub_ne_zero.mpr h0
  have no := sub_ne_zero.mpr h1
  have on := sub_ne_zero.mpr h1.symm
  field_simp
  ring

theorem series (ha : 0 < α) (hc : 0 < c) (hu : 0 ≤ u) (hz : ‖z‖ < 1) :
    HasSum (fun k => (coeff α c u k : ℂ)*z^k) (seriesValue α c u z) := by
  obtain ⟨D⟩ := primeExtension_exists
  rw [← identity ha c u hz D]
  have hw := hz.trans ((wall_gt ha).trans_eq (wall_norm ha).symm)
  refine ((primeGenerator D ha hc.le hu hz).sub
    (Poles.simple_series hw (weight α c u (wall α)/2))).congr_fun ?_
  intro k
  rw [square_residue ha,coeff]
  push_cast
  simp only [pow_succ,div_eq_mul_inv,mul_inv]
  ring

lemma count_pos (ha : 0 < α) (hz : ‖z‖ < outer α) (h : riemannZeta (arg α z) = 0) :
    0 < count (arg α z) := by
  have hx := (inside_zero ha (hz.trans_le (outer_le ha)) h).1
  have ne : z ≠ 1 := by rintro rfl; simp at hx
  rw [Nat.pos_iff_ne_zero,Ne,count_away (arg_ne_one ha ne)]
  exact not_not.mpr h

theorem singular_iff (rh : RiemannHypothesis) (ha : 0 < α) (hc : 0 < c)
    (u : ℝ) (hz : ‖z‖ < outer α) :
    ¬ AnalyticAt ℂ (seriesValue α c u) z ↔ riemannZeta (arg α z) = 0 := by
  have h := regular_pole rh ha hz c u
  constructor
  · intro hi
    by_contra hne
    apply hi
    apply h.congr
    filter_upwards with w
    simp [seriesValue,principalRest,no_root hne]
  intro zero hf
  have hx := (inside_zero ha (hz.trans_le (outer_le ha)) zero).1
  have nz : PrimePoles.residue α c u z ≠ 0 := by
    rw [PrimePoles.residue,order,weight_shift]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (count_pos ha hz zero).ne')
      (mul_ne_zero (Complex.exp_ne_zero _) (weight_ne ha hc hx))
  have ct : ContinuousAt (fun w => (w-z)*(seriesValue α c u w-principalRest α c u z w)) z :=
    (continuousAt_id.sub continuousAt_const).mul (hf.continuousAt.sub h.continuousAt)
  have val := ct.tendsto.mono_left (nhdsWithin_le_nhds (s:={z}ᶜ))
  have cst : Tendsto (fun _ : ℂ => PrimePoles.residue α c u z) (𝓝[≠] z) (𝓝 0) := by
    simp only [sub_self,zero_mul] at val
    apply val.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    change w ≠ z at hw
    rw [principal ha c u hw,add_sub_cancel_left,mul_div_cancel₀ _ (sub_ne_zero.mpr hw)]
  exact nz (tendsto_nhds_unique tendsto_const_nhds cst)

end Disk.Recovery
end
