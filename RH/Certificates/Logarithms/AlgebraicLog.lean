module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A price is recorded as a positive rational and a positive denominator.
To compare two prices, raise the two rationals to the opposite powers.
No logarithm has to be rounded, even at an equality. -/
@[expose] public section
namespace ExactPrice

structure Amount where
  base : ℚ
  degree : ℕ
  pos : 0 < base
  live : 0 < degree
  deriving Repr

namespace Amount

def zero : Amount := ⟨1,1,by decide,by decide⟩

def ofNat (n : ℕ) : Amount := if h : 0 < n then
  ⟨n,1,by exact_mod_cast h,by decide⟩ else zero

def add (a b : Amount) : Amount :=
  let d := Nat.lcm a.degree b.degree
  ⟨a.base ^ (d/a.degree) * b.base ^ (d/b.degree), d,
   mul_pos (pow_pos a.pos _) (pow_pos b.pos _), Nat.lcm_pos a.live b.live⟩

def scale (r : ℚ) (a : Amount) : Amount :=
  ⟨a.base ^ r.num, a.degree * r.den, zpow_pos a.pos _, Nat.mul_pos a.live r.den_pos⟩

def le (a b : Amount) : Bool := decide (a.base ^ b.degree ≤ b.base ^ a.degree)

noncomputable def val (a : Amount) : ℝ := Real.log (a.base:ℝ) / a.degree

theorem base_pos (a : Amount) : 0 < (a.base:ℝ) := by exact_mod_cast a.pos
theorem deg_pos (a : Amount) : 0 < (a.degree:ℝ) := by exact_mod_cast a.live

@[simp] theorem val_zero : zero.val = 0 := by simp [val, zero]

@[simp] theorem val_nat (n : ℕ) : (ofNat n).val = Real.log n := by
  by_cases h : 0 < n
  · simp [ofNat, h, val]
  · have hn := Nat.eq_zero_of_not_pos h
    simp [hn,ofNat]

theorem expand (a : Amount) (d : ℕ) (live : 0 < d) (mul : a.degree ∣ d) :
    Real.log ((a.base:ℝ) ^ (d / a.degree)) / d = a.val := by
  rw [Real.log_pow,val,div_eq_div_iff (by positivity) a.deg_pos.ne']
  have eq : (↑(d / a.degree):ℝ) * (a.degree:ℝ) = d := by
    exact_mod_cast Nat.div_mul_cancel mul
  rw [mul_comm _ (Real.log _),mul_assoc,eq]

@[simp] theorem val_add (a b : Amount) : (add a b).val = a.val + b.val := by
  have hd := Nat.lcm_pos a.live b.live
  simp only [val,add,Rat.cast_mul,Rat.cast_pow]
  rw [Real.log_mul (pow_pos a.base_pos _).ne' (pow_pos b.base_pos _).ne',add_div,
    a.expand _ hd (Nat.dvd_lcm_left _ _),b.expand _ hd (Nat.dvd_lcm_right _ _)]
  rfl

@[simp] theorem val_scale (q : ℚ) (a : Amount) :
    (scale q a).val = (q:ℝ) * a.val := by
  simp only [val, scale, Rat.cast_zpow, Real.log_zpow, Nat.cast_mul]
  rw [Rat.cast_def q]
  ring

@[simp] theorem le_iff (a b : Amount) : le a b = true ↔ a.val ≤ b.val := by
  rw [le,decide_eq_true_eq,val,val,div_le_div_iff₀ a.deg_pos b.deg_pos,
    mul_comm _ (b.degree:ℝ),mul_comm _ (a.degree:ℝ),← Real.log_pow,← Real.log_pow,
    Real.log_le_log_iff (pow_pos a.base_pos _) (pow_pos b.base_pos _)]
  norm_cast

end Amount
end ExactPrice
