-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Analysis.Poles.NearestTies

noncomputable section
open scoped ComplexConjugate
open OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Disk

/-- For J above this explicit lower bound, the requested exponent exceeds
the horizontal distance from the given zero to the line Re s = 1. -/
theorem choose_J {s : ℂ} (hs : 1/2 < s.re) :
    ∃ J : ℕ, 100000 ≤ J ∧ 1 - s.re < (J:ℝ) / (2 * (J:ℝ) + 100) := by
  have hd : 0 < 2 * s.re - 1 := by linarith
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (100000:ℝ) ((100 * (1-s.re))/(2*s.re-1)))
  obtain ⟨hl,hr⟩ := max_lt_iff.mp hJ
  refine ⟨J,by exact_mod_cast hl.le, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  linarith only [(div_lt_iff₀ hd).mp hr]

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

end Disk
