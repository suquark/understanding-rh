module
public import RH.Prices.Places.Slopes.OffsetPool
public import RH.Prices.Places.Profiles.OffsetLineage
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! Explicit rational room for every block. The radius can be chosen
before evaluating the real centers or the distribution of primes. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain High Primes
namespace ExactPrice.Offset.SlopeStep
open High.History

def cut (t : Book) : ℚ := 1 / (2 * cap t)
def drift (t : Book) (A N : ℕ) : ℚ := (cut t * (1 / (8*A))) / (N+1)
def reserve (t : Book) (A N : ℕ) : ℚ :=
  min 1 (min ((1 / (3600 * cap t ^ 3))/16)
    (rise t N * drift t A N / 16)) / 2

variable {P : ScaleParams} {A N : ℕ} {t : Book} {b : High.Batch}
    (ha : 0 < A) (hc : P.c = 1/(2*A))
    (good : t.good) (used : b ∈ t.hist.flatten)

lemma cut_pos (t : Book) : 0 < (cut t:ℝ) := by
  have cap0 := zero_lt_one.trans_le (cap_pos t)
  simp only [cut,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat]
  positivity

include good used in
lemma cut_le (r : Radius) : (cut t:ℝ) ≤ b.left r := by
  have inv : (cap t:ℝ)⁻¹ ≤ b.scale := by
    simpa only [one_div,inv_inv] using
      one_div_le_one_div_of_le (inv_pos.mpr b.scale_pos) (scale_control good used).2
  calc
    _ = (cap t:ℝ)⁻¹/2 := by simp [cut,div_eq_mul_inv,mul_comm]
    _ ≤ _ := (by gcongr : (cap t:ℝ)⁻¹/2 ≤ b.scale/2).trans (b.half_scale_le_left r)

include ha hc in
lemma outer_eq : (1 : ℝ)/(8*A) = (radius P).outer := by
  have h := Slopes.highStep_cast P ha hc
  push_cast at h
  have ha' : 0 < (A:ℝ) := by exact_mod_cast ha
  have hx := (radius P).outer_pos
  rw [eq_div_iff hx.ne'] at h
  rw [div_eq_iff (by positivity)]
  linarith only [h]

include ha hc good used in
lemma usable_gap (N : ℕ) :
    (drift t A N:ℝ) ≤ b.left (radius P) ∧
    (drift t A N:ℝ) ≤ (b.right (radius P) - b.left (radius P)) / (N+1:ℝ) := by
  let r := radius P
  have c := cut_le good used r
  have p := cut_pos t
  have cp : (cut t:ℝ) * r.outer ≤ b.left r :=
    (mul_le_of_le_one_right p.le (by linarith [r.outer_small])).trans c
  have e : (drift t A N:ℝ) = ((cut t:ℝ) * r.outer) / (N+1:ℝ) := by
    unfold drift
    push_cast
    rw [outer_eq ha hc]
  rw [e]
  refine ⟨(div_le_self (mul_nonneg p.le r.outer_pos.le) (by simp)).trans cp,?_⟩
  have rise : b.left r * r.outer ≤ b.scale - b.left r := by
    have h := left_gap r b
    rw [div_mul_eq_mul_div,le_div_iff₀ r.outer_pos] at h
    linarith only [h]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_right c r.outer_pos.le).trans
    (rise.trans (sub_le_sub_right (b.scale_lt_right r).le _))

include ha in
lemma reserve_pos (t : Book) (N : ℕ) : 0 < (reserve t A N:ℝ) := by
  have h := zero_lt_one.trans_le (cap_pos t)
  unfold reserve rise drift cut
  push_cast
  positivity

variable {v : Tent} {d u peak ε ρ : ℝ}

lemma room_ok (fit : calibrated t v d u peak ε)
    (a : (drift t A N:ℝ) ≤ d) (c : (drift t A N:ℝ) ≤ (u-d)/(N+1:ℝ)) :
    2*(reserve t A N:ℝ) ≤
      Bend.room N d u (height v d u peak (ε/2)) / 16 := by
  have cap0 := zero_lt_one.trans_le (cap_pos t)
  have up : 0 < u+1 := add_pos fit.1 one_pos
  have bump0 : 0 < (rise t N:ℝ) := by
    unfold rise
    push_cast
    positivity
  have eps : 1/(3600 * (cap t:ℝ)^3) ≤ height v d u peak (ε/2) := by
    rw [fit.2,halfMargin]
    have e : 1 ≤ u + 1 := by linarith only [fit.1]
    field_simp
    nlinarith only [e]
  rw [reserve,Rat.cast_div,Rat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [Rat.cast_min,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
  rw [Bend.room,← rise_eq N fit]
  apply (min_le_right _ _).trans
  rw [le_div_iff₀ (by norm_num)]
  refine le_min ?_ ?_
  · rw [← le_div_iff₀ (by norm_num : 0 < (16:ℝ))]
    exact (min_le_left _ _).trans (div_le_div_of_nonneg_right eps (by norm_num))
  · rw [← le_div_iff₀ (by norm_num : 0 < (16:ℝ))]
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (le_min (mul_le_mul_of_nonneg_left a bump0.le) (mul_le_mul_of_nonneg_left c bump0.le))
      (by norm_num))

lemma reserve_le (t : Book) (A N : ℕ) : 2*(reserve t A N:ℝ) ≤ 1 := by
  rw [reserve,Rat.cast_div,Rat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [Rat.cast_min,Rat.cast_one]
  exact min_le_left _ _

end ExactPrice.Offset.SlopeStep
end
