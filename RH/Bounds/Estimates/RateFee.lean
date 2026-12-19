module
public import RH.Bounds.Estimates.RateLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Read the fee at a rational multiple of the positive intercept.
The returned amount is an exact logarithm of a positive rational.
Zero or negative arguments are outside the specification. -/
@[expose] public section
open Real OAI.NumberTheory.ExtendedRiemannHypothesis Activation PriceDescent
namespace ExactPrice.Temperatures

def power (q : ℚ) (k : ℕ) : ℚ :=
  1 - ((1 + q/(repeats q k:ℚ)) ^ repeats q k)⁻¹

def value (q : ℚ) (k : ℕ) : Amount :=
  if h : 0 < power q k then Amount.scale (-1) ⟨power q k,1,h,by decide⟩ else Amount.zero

theorem power_eq (k : ℕ) {q : ℚ} (h : 0 < q) :
    (power q k:ℝ) = 1-exp (-point q k) := by
  have y : 0 < (q:ℝ) := by exact_mod_cast h
  have t : 0 < (repeats q k:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [power,point,exp_neg,exp_nat_mul,exp_log (by positivity)]
  push_cast
  rfl

theorem value_eq (k : ℕ) {q : ℚ} (h : 0 < q) :
    (value q k).val = fee (point q k) := by
  have hi : 0 < (power q k:ℝ) := by
    rw [power_eq k h]
    exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (point_bounds h k).1))
  rw [value,dite_eq_left (show 0 < power q k by exact_mod_cast hi),Amount.val_scale,fee]
  simp [Amount.val,power_eq k h]

namespace Height
def feeAt (v : Height) (a : ℚ) (k : ℕ) := value (v.floorValue k a) k

variable {s : Tent} {v : Height}
theorem Matches.feeAt_ok (h : v.Matches s) (k : ℕ) {a : ℚ} (ha : 0 < a) :
    |(v.feeAt a k).val - fee ((a:ℝ)*s.row.b)| ≤ (Grid.rounding k).val := by
  obtain ⟨pos,b,lo⟩ := h.relative k ha
  have qp : 0 < v.floorValue k a := by exact_mod_cast pos
  obtain ⟨p,m,up⟩ := point_bounds qp k
  rw [feeAt,value_eq k qp]
  have f : 1 ≤ (fine k:ℝ) := by
    unfold fine
    exact_mod_cast (by omega : 1 ≤ 8*(k+1))
  exact (combined b lo f p m up).trans (fine_le k)

end Height
end ExactPrice.Temperatures
end
