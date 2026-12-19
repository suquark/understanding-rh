module
public import RH.Certificates.Elimination.LogRow

/-! The sum of the absolute coefficients bounds the effect of changing all readings. -/
@[expose] public section
namespace ExactPrice.Correction
variable {X : Type*}

def weight : Lin X → ℚ
  | .var _ => 1
  | .const _ => 0
  | .plus f g => weight f + weight g
  | .mul r f => |r| * weight f

theorem weight_nn (f : Lin X) : 0 ≤ weight f := by
  induction f with
  | var | const => simp [weight]
  | plus f g h k => exact add_nonneg h k
  | mul r f h => exact mul_nonneg (abs_nonneg _) h

theorem movement (f : Lin X) {u v : X → ℝ} {t : ℝ} (near : ∀ j, |v j-u j| ≤ t) :
    |f.eval v - f.eval u| ≤ (weight f : ℝ)*t := by
  induction f with
  | var i => simpa only [weight,Lin.eval,Rat.cast_one,one_mul] using near i
  | const => simp [weight,Lin.eval]
  | plus f g h k =>
    rw [weight,Rat.cast_add,add_mul,Lin.eval,Lin.eval,add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add h k)
  | mul r f h =>
    rw [weight,Rat.cast_mul,Rat.cast_abs,mul_assoc,Lin.eval,Lin.eval,←mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end ExactPrice.Correction
end
