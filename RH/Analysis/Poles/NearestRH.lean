import RH.Analysis.Poles.NearestEstimate

noncomputable section
open scoped ComplexConjugate
open OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Disk

/-- Choose one admissible parameter after listing the possible zeros. The
minimum is taken in that fixed finite list. Every zero in the smaller
transformed disk is then proved to come from the list. -/
theorem no_right_zero (bound : NearestBound) {s : ℂ} (hs : riemannZeta s = 0) :
    s.re ≤ 1/2 := by
  classical
  by_contra! hx
  obtain ⟨J,hJ,hκ⟩ := choose_J hx
  let κ := ((J:ℝ) - 1) / (2 * (J:ℝ) + 100)
  let δ := 1 / (4 * (J:ℝ) + 200)
  have hk : κ < 1 / 2 := by
    unfold κ
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) J]
  obtain ⟨A,hA,go⟩ := choose_cut hκ (by unfold δ; positivity : 0 < δ)
  obtain ⟨Z,mem⟩ := bounded_zeros (2*A+4)
  obtain ⟨α,hl,hu,unique⟩ := choose_alpha Z A (by linarith)
  have hα := hA.trans hl.le
  have hp : 0 < α := by linarith
  obtain ⟨gain,cheap⟩ := go α hl
  have first : ‖point α s‖ < 1 + 1 / (2 * α) := by
    have h : α * (‖point α s‖ - 1) < 1 / 2 := cheap.trans hk
    apply lt_of_mul_lt_mul_left _ hp.le
    have eq : α * (1 / (2 * α)) = 1 / 2 := by field_simp
    linarith only [h,eq]
  have hw : 1 + 1 / (2 * α) ≤ 1 + 1/α :=
    add_le_add_right (one_div_le_one_div_of_le hp (by linarith)) _
  have listed {z : ℂ} (small : ‖z‖ ≤ 1 + 1/α)
      (zero : riemannZeta (1 - (α:ℂ) * (z - 1)) = 0) :
      1 - (α:ℂ) * (z - 1) ∈ Z :=
    (mem _).mpr ⟨disk_bound hp hu.le small,zero⟩
  have hsZ : s ∈ Z := by
    have h := listed (first.le.trans hw) (by rw [restore hp]; exact hs)
    rwa [restore hp] at h
  obtain ⟨t,ht,hmin⟩ := Z.exists_min_image (fun t => ‖point α t‖) ⟨s,hsZ⟩
  obtain ⟨R,htR,hR,gap⟩ := radius_gap Z (fun t => ‖point α t‖) ((hmin s hsZ).trans_lt first)
  have hz : riemannZeta (1 - (α:ℂ) * (point α t - 1)) = 0 := by
    rw [restore hp]
    exact ((mem t).mp ht).2
  have pair : ∀ z : ℂ, ‖z‖ ≤ R → riemannZeta (1 - (α:ℂ) * (z - 1)) = 0 →
      z = point α t ∨ z = conj (point α t) := by
    intro z hr he
    let w := 1 - (α:ℂ) * (z - 1)
    have hw : w ∈ Z := listed ((hr.trans hR.le).trans hw) he
    have eq : point α w = z := recover hp z
    have small : ‖point α w‖ ≤ R := by rwa [eq]
    have same := (gap w hw small).antisymm (hmin w hw)
    rw [← eq]
    rcases unique w hw t ht same with e|e
    · exact Or.inl (congrArg _ e)
    · right
      rw [e]
      simp [point]
  have ge : κ ≤ α * Real.log ‖point α t‖ := use_bound bound hJ hα gain htR hR hz pair
  have hn : 0 < ‖point α t‖ := lt_trans zero_lt_one <|
    (inside_zero hp ((htR.trans hR).trans_le hw) hz).1.trans_le (Complex.re_le_norm _)
  apply cheap.not_ge
  exact ge.trans <| mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos hn).trans (sub_le_sub_right (hmin s hsZ) 1)) hp.le

/-- Away from the trivial zeros, the gamma denominator cannot account
for a zero. The completed functional equation then reflects the zero. -/
theorem reflected {s : ℂ} (hs : riemannZeta s = 0)
    (nt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) :
    riemannZeta (1 - s) = 0 := by
  have h0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hs
    norm_num at hs
  have hΓ : Complex.Gammaℝ s ≠ 0 := by
    intro h
    obtain ⟨_ | n, he⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    · exact h0 (by simpa using he)
    · exact nt ⟨n,by simpa [neg_mul] using he⟩
  rw [riemannZeta_def_of_ne_zero h0,div_eq_zero_iff] at hs
  rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr (Ne.symm h1)),
      completedRiemannZeta_one_sub,hs.resolve_right hΓ,zero_div]

theorem rh_of_nearest (h : NearestBound) : RiemannHypothesis := by
  intro s hs nt h1
  apply (no_right_zero h hs).antisymm
  have h' := no_right_zero h (reflected hs nt h1)
  rw [Complex.sub_re,Complex.one_re] at h'
  linarith only [h']

end Disk
