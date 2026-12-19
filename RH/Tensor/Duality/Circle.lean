module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! A lower bound for chordal distance in terms of distance to the nearest integer. -/

@[expose] public noncomputable section
namespace MeshCircle

def phase (r : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * r) * Complex.I)

lemma phase_add (r s : ℝ) : phase (r + s) = phase r * phase s := by
  simp only [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_neg (r : ℝ) : phase (-r) = (phase r)⁻¹ := by
  simp only [phase, mul_neg, Complex.ofReal_neg, neg_mul, Complex.exp_neg]

lemma phase_sub (r s : ℝ) : phase (r - s) = phase r / phase s := by
  rw [sub_eq_add_neg, phase_add, phase_neg, div_eq_mul_inv]

lemma phase_conj (r : ℝ) : star (phase r) = phase (-r) := by
  rw [phase, phase, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

lemma phase_eq_one_iff (r : ℝ) : phase r = 1 ↔ ∃ k : ℤ, r = k := by
  have e : (↑(2 * Real.pi * r) : ℂ) * Complex.I =
      (r : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  have h : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [phase, Complex.exp_eq_one_iff, e]
  simp only [mul_left_inj' h, ← Complex.ofReal_intCast, Complex.ofReal_inj]

@[simp] lemma phase_intCast (k : ℤ) : phase k = 1 :=
  (phase_eq_one_iff _).mpr ⟨k, rfl⟩

lemma phase_re (r : ℝ) : (phase r).re = Real.cos (2 * Real.pi * r) :=
  Complex.exp_ofReal_mul_I_re _

/-- A positive deficit below the chord would double at another
    point of the same interval. Every deficit is at most one. -/
private theorem chord {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    2*t ≤ Real.sin (Real.pi*t) := by
  have nn {x : ℝ} (h : 0 ≤ x) (u : x ≤ 1/2) : 0 ≤ Real.sin (Real.pi*x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg h)
      (mul_le_of_le_one_right Real.pi_nonneg (by linarith))
  have bound (n : ℕ) {x : ℝ} (h : 0 ≤ x) (u : x ≤ 1/2) :
      (2:ℝ)^n * (2*x - Real.sin (Real.pi*x)) ≤ 1 := by
    induction n generalizing x with
    | zero => rw [pow_zero,one_mul]; linarith only [nn h u,u]
    | succ n ih =>
      obtain ⟨b,hb,lo,hi⟩ : ∃ b : ℝ, Real.sin (Real.pi*b) = 2*b ∧
          0 ≤ 2*x-b ∧ 2*x-b ≤ 1/2 := by
        by_cases z : x ≤ 1/4
        · exact ⟨0,by simp,by linarith,by linarith⟩
        · exact ⟨1/2,by rw [←mul_div_assoc,mul_one,Real.sin_pi_div_two];norm_num,
            by linarith,by linarith⟩
      have e := Real.sin_add_sin (Real.pi*(2*x-b)) (Real.pi*b)
      rw [hb,show (Real.pi*(2*x-b)+Real.pi*b)/2 = Real.pi*x by ring] at e
      have m := e.trans_le
        (mul_le_of_le_one_right (mul_nonneg zero_le_two (nn h u)) (Real.cos_le_one _))
      rw [pow_succ,mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (ih lo hi)
      linarith only [m]
  by_contra! bad
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (1/(2*t-Real.sin (Real.pi*t)))
    (by norm_num : (1:ℝ)<2)
  exact (bound n ht hu).not_gt ((div_lt_iff₀ (sub_pos.mpr bad)).mp h)

/-- Round once, then apply the chord bound on the central half-turn. -/
theorem gap (r : ℝ) : ∃ k : ℤ, 16 * (r - k)^2 ≤ 2 - 2 * (phase r).re := by
  let u := r - (round r : ℝ)
  have periodic : phase u = phase r := by
    unfold u
    rw [phase_sub, phase_intCast, div_one]
  refine ⟨round r, ?_⟩
  have h := pow_le_pow_left₀ (by positivity) (chord (abs_nonneg u) (abs_sub_round r)) 2
  rw [mul_pow,sq_abs,Real.sin_sq_eq_half_sub,←mul_assoc,
    ←abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi),←abs_mul,Real.cos_abs,←phase_re,
    periodic] at h
  change 16*u^2 ≤ _
  linarith only [h]

end MeshCircle
