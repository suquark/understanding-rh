module
public import RH.Bounds.Estimates.RatePoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The positive intercept B satisfies B^k = v.rad with k>0.
Choose a resolution whose integer numerator is at least fine k.
The resulting relative error remains valid at all positive scales. -/
@[expose] public section
open Real OAI.NumberTheory.ExtendedRiemannHypothesis Activation
namespace ExactPrice.Temperatures

namespace Height
def level (v : Height) (k : ℕ) := ⌈(fine k:ℚ)/min 1 v.rad⌉₊
def floorValue (v : Height) (k : ℕ) (a : ℚ) := a * v.approx (v.level k)

variable {s : Tent} {v : Height} (h : v.Matches s)
include h

theorem Matches.below : ((min 1 v.rad:ℚ):ℝ) ≤ s.row.b := by
  rw [Rat.cast_min,Rat.cast_one,← h.eq]
  rcases le_total 1 s.row.b with c|c
  · exact min_le_of_left_le c
  apply min_le_of_right_le
  simpa using pow_le_pow_of_le_one h.positive.le c h.pos

theorem Matches.steps_big (k : ℕ) : fine k ≤ v.steps (v.level k) := by
  rw [h.floor,Nat.le_floor_iff (mul_nonneg (by positivity) h.positive.le)]
  have p : 0 < ((min 1 v.rad:ℚ):ℝ) := by exact_mod_cast lt_min one_pos h.rad_pos
  have m := (Rat.cast_le (K:=ℝ)).mpr (Nat.le_ceil ((fine k:ℚ)/min 1 v.rad))
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at m
  have g := (div_le_iff₀ p).mp m
  exact g.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) h.below p.le
    (by positivity))

theorem Matches.relative (k : ℕ) {a : ℚ} (ha : 0 < a) :
    let q : ℝ := v.floorValue k a
    0 < q ∧ q ≤ (a:ℝ)*s.row.b ∧ (a:ℝ)*s.row.b ≤ q*(1+1/(fine k:ℝ)) := by
  let d := v.level k
  let u : ℝ := d+1
  let f : ℝ := fine k
  have fa : 0 < f := Nat.cast_pos.mpr (Nat.mul_pos (by decide) (Nat.succ_pos _))
  have ba : 0 < (a:ℝ) := by exact_mod_cast ha
  have hu : 0 < u := by unfold u; positivity
  have lo : f ≤ (v.steps d:ℝ) := Nat.cast_le.mpr (h.steps_big k)
  have hi : (v.steps d:ℝ) ≤ u*s.row.b := by
    rw [h.floor]
    exact Nat.floor_le (mul_nonneg hu.le h.positive.le)
  have top : u*s.row.b < (v.steps d:ℝ)+1 := by rw [h.floor]; exact Nat.lt_floor_add_one _
  dsimp only
  have eq : (v.floorValue k a:ℝ) = (a:ℝ) * ((v.steps d:ℝ)/u) := by
    simp [floorValue,approx,u,d]
  rw [eq]
  refine ⟨mul_pos ba (div_pos (fa.trans_le lo) hu),?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ ba.le
    rwa [div_le_iff₀ hu,mul_comm]
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ba.le
    rw [div_mul_eq_mul_div,le_div_iff₀ hu,mul_comm]
    refine top.le.trans ?_
    rw [mul_add,mul_one,←mul_div_assoc,mul_one]
    exact add_le_add_right ((one_le_div fa).mpr lo) _

end Height

theorem combined {x q t : ℝ} (h : q ≤ x)
    (e : x ≤ q*(1+1/t)) (ht : 1 ≤ t) {y : ℝ} (p : 0 < y)
    (a : y ≤ q) (b : q ≤ y*(1+1/t)) : |fee y - fee x| ≤ 3/t := by
  have u : 0 < t := zero_lt_one.trans_le ht
  apply fee_gap p (a.trans h) (by positivity)
  have i := e.trans (mul_le_mul_of_nonneg_right b (by positivity))
  suffices (1+1/t)*(1+1/t) ≤ 1+3/t by
    have j := (mul_le_mul_of_nonneg_left this p.le)
    rw [←mul_assoc] at j
    linarith only [i,j]
  have z := mul_le_mul_of_nonneg_right ((one_div_le_one_div_of_le one_pos ht).trans_eq
    (by norm_num : (1:ℝ)/1 = 1)) (by positivity : 0 ≤ 1/t)
  rw [show 3/t=3*(1/t) by ring]
  linarith only [z]

end ExactPrice.Temperatures
end
