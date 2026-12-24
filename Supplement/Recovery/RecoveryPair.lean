import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The four observations have a common phase. The determinants
are scaled by the squared amplitude, never by an individual observation. -/
noncomputable section
open scoped ComplexConjugate Topology
open Filter
namespace Disk.Recovery

def wave (A z : ℂ) (j : ℕ) : ℝ := 2 * (A*z^j).re

def det (d : ℕ → ℝ) := d 0 * d 2 - d 1 * d 1
def numP (d : ℕ → ℝ) := d 0 * d 3 - d 1 * d 2
def numQ (d : ℕ → ℝ) := d 1 * d 3 - d 2 * d 2
def P (d : ℕ → ℝ) := numP d / det d
def Q (d : ℕ → ℝ) := numQ d / det d

theorem wave_det (A z : ℂ) :
    det (wave A z) = -4*z.im^2 * ‖A‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [det,wave,pow_zero,pow_one,pow_two,mul_one,Complex.mul_re,Complex.mul_im]
  ring

theorem recurrence (A z : ℂ) (j : ℕ) :
    wave A z (j+2) = 2*z.re*wave A z (j+1) - ‖z‖^2*wave A z j := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [wave,pow_succ,← mul_assoc,Complex.mul_re,Complex.mul_im]
  ring

theorem wave_P (A z : ℂ) :
    numP (wave A z) = (-4*z.im^2*(2*z.re))*‖A‖^2 := by
  have e : numP (wave A z) = det (wave A z)*(2*z.re) := by
    rw [numP,det,recurrence A z 1,recurrence A z 0]
    ring
  rw [e,wave_det]
  ring

theorem wave_Q (A z : ℂ) :
    numQ (wave A z) = (-4*z.im^2*‖z‖^2)*‖A‖^2 := by
  have e : numQ (wave A z) = det (wave A z)*‖z‖^2 := by
    rw [numQ,det,recurrence A z 1,recurrence A z 0]
    ring
  rw [e,wave_det]
  ring

def Near (d : ℕ → ℕ → ℝ) (A : ℕ → ℂ) (z : ℂ) : Prop :=
  ∀ j ≤ 3, Tendsto (fun n => (d n j - wave (A n) z j)/‖A n‖) atTop (𝓝 0)

variable {d : ℕ → ℕ → ℝ} {A : ℕ → ℂ} {z : ℂ}

lemma bounded_wave (A : ℕ → ℂ) (z : ℂ) (j : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun n => ‖wave (A n) z j / ‖A n‖‖) := by
  refine ⟨2*‖z‖^j,eventually_map.mpr (Eventually.of_forall fun n => ?_)⟩
  change ‖wave (A n) z j / ‖A n‖‖ ≤ _
  by_cases h : A n = 0
  · simp [h,wave]
  rw [norm_div,Real.norm_of_nonneg (norm_nonneg _),div_le_iff₀ (norm_pos_iff.mpr h)]
  rw [wave,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have t := Complex.abs_re_le_norm (A n*z^j)
  rw [norm_mul,norm_pow] at t
  exact (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem Near.product (h : Near d A z) (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) :
    Tendsto (fun n => (d n i*d n j-wave (A n) z i*wave (A n) z j)/‖A n‖^2)
      atTop (𝓝 0) := by
  have l := (h i hi).zero_mul_isBoundedUnder_le (g:=fun n => wave (A n) z j / ‖A n‖)
    (bounded_wave A z j)
  have r := (h j hj).zero_mul_isBoundedUnder_le (g:=fun n => wave (A n) z i / ‖A n‖)
    (bounded_wave A z i)
  have e := (l.add r).add ((h i hi).mul (h j hj))
  simp only [add_zero,zero_mul] at e
  apply e.congr'
  filter_upwards with n
  simp only [div_eq_mul_inv]
  ring

theorem Near.minor (h : Near d A z) (nz : ∀ n, A n ≠ 0)
    (i j k l : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) (hk : k ≤ 3) (hl : l ≤ 3)
    (c : ℝ) (eq : ∀ a, wave a z i*wave a z j - wave a z k*wave a z l = c*‖a‖^2) :
    Tendsto (fun n => (d n i*d n j-d n k*d n l)/‖A n‖^2) atTop (𝓝 c) := by
  have t := ((h.product i j hi hj).sub (h.product k l hk hl)).add
    (tendsto_const_nhds (x:=c))
  simp only [sub_zero,zero_add] at t
  apply t.congr'
  filter_upwards with n
  have hn := norm_ne_zero_iff.mpr (nz n)
  have p := eq (A n)
  field_simp
  linear_combination -p

end Disk.Recovery
end
