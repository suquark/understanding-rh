import RH.Analysis.Poles.NearestTies

noncomputable section
open scoped ComplexConjugate
open OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Disk

/-- For J above this explicit lower bound, the requested exponent exceeds
the horizontal distance from the given zero to the line Re s = 1. -/
theorem choose_J {s : ℂ} (hs : 1/2 < s.re) :
    ∃ J : ℕ, 100000 ≤ J ∧ 1 - s.re < ((J:ℝ) - 1) / (2 * (J:ℝ) + 100) := by
  have hd : 0 < 2 * s.re - 1 := by linarith
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (100000:ℝ) ((100 * (1-s.re)+1)/(2*s.re-1)))
  obtain ⟨hl,hr⟩ := max_lt_iff.mp hJ
  refine ⟨J,by exact_mod_cast hl.le, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  linarith only [(div_lt_iff₀ hd).mp hr]

/-- The strict inequality follows already from a quadratic bound for the norm.
The elementary estimate log x ≤ x − 1 will thus suffice after minimization. -/
theorem choose_cut {s : ℂ} {κ δ : ℝ} (hs : 1 - s.re < κ) (hd : 0 < δ) :
    ∃ A : ℝ, 4 ≤ A ∧ ∀ α > A, 256 ≤ α * δ ^ 2 ∧ α * (‖point α s‖ - 1) < κ := by
  let D := (1 - s.re) ^ 2 + s.im ^ 2
  let c := 2 * (κ - (1 - s.re))
  have hc : 0 < c := mul_pos (by norm_num) (sub_pos.mpr hs)
  let A := max 4 (max (256 / δ ^ 2) (D / c))
  have ha : 4 ≤ A := le_max_left _ _
  refine ⟨A,ha,fun α hα => ?_⟩
  have hp : 0 < α := by linarith
  obtain ⟨hz,h⟩ := max_lt_iff.mp ((le_max_right _ _).trans_lt hα)
  refine ⟨(div_lt_iff₀ (by positivity)).mp hz |>.le,?_⟩
  have hD := (div_lt_iff₀ hc).mp h
  unfold D c at hD
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [squared hp s, hD, sq_nonneg (α * ‖point α s‖ - α)]

/-- A zero inside this disk has transformed real part above 1.
Its original real part is positive, so real nonvanishing rules out a real point. -/
theorem inside_zero {α : ℝ} (hp : 0 < α) {z : ℂ} (h : ‖z‖ < 1 + 1 / α)
    (hz : riemannZeta (1 - (α:ℂ) * (z - 1)) = 0) :
    1 < z.re ∧ z.im ≠ 0 := by
  let s := 1 - (α:ℂ) * (z - 1)
  have hs : s.re = 1 - α * (z.re - 1) := by simp [s,Complex.mul_re]
  have hu : s.re < 1 := lt_of_not_ge fun he => riemannZeta_ne_zero_of_one_le_re he hz
  have hl : 0 < s.re := by
    have ht := (Complex.re_le_norm z).trans_lt h
    have hk := mul_lt_mul_of_pos_left ht hp
    linarith only [hs,hk, (mul_div_cancel₀ 1 hp.ne' : α * (1/α) = 1)]
  constructor
  · by_contra! hc
    linarith only [hs,hu,mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hc)]
  · intro he
    have e : (s.re:ℂ) = s := Complex.ext rfl (by simp [s,Complex.mul_im,he])
    apply riemannZeta_real_ne_zero hl hu
    rw [e]
    exact hz

/-- If the nearest point is below the axis, use its conjugate for the test. -/
theorem use_bound (bound : NearestBound) {J : ℕ} (hJ : 100000 ≤ J) {α : ℝ} (hα : 4 ≤ α)
    (hδ : 256 ≤ α * (1 / (4 * (J:ℝ) + 200)) ^ 2)
    {a : ℂ} {R : ℝ} (ha : ‖a‖ < R) (hr : R < 1 + 1 / (2 * α))
    (hz : riemannZeta (1 - (α:ℂ) * (a - 1)) = 0)
    (uniq : ∀ z : ℂ, ‖z‖ ≤ R → riemannZeta (1 - (α:ℂ) * (z - 1)) = 0 →
      z = a ∨ z = conj a) :
    ((J:ℝ) - 1) / (2 * (J:ℝ) + 100) ≤ α * Real.log ‖a‖ := by
  have hp : 0 < α := by linarith
  have hw : 1 + 1 / (2 * α) ≤ 1 + 1 / α :=
    add_le_add_right (one_div_le_one_div_of_le hp (by linarith)) _
  obtain ⟨hl,hi⟩ := inside_zero hp ((ha.trans hr).trans_le hw) hz
  have ht := hl.trans_le (Complex.re_le_norm a)
  rcases lt_or_gt_of_ne hi with hd|hu
  · have eq : 1 - (α:ℂ) * (conj a - 1) = conj (1 - (α:ℂ) * (a - 1)) := by simp
    rw [← Complex.norm_conj a]
    refine bound J hJ α hα hδ (conj a) R (by simpa) (by simpa) hr ?_ ?_ ?_ ?_
    · simpa using hd
    · simpa using hl
    · rw [eq,riemannZeta_conj,hz,map_zero]
    · intro z h e
      simpa using (uniq z h e).symm
  · exact bound J hJ α hα hδ a R ht ha hr hu hl hz uniq

end Disk
