import RH.Digits.Increments.BinaryAccount

/-! Check the input profile, its use at twice the argument and the
reflected cost on the same pair of points. -/
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
namespace UniformDigits.FanSaving
open BinaryConvex BinaryProfile BinaryAccount
variable (B : ℕ) (hb : 16 ≤ B)

/-- The positive part can be taken after the split or on each bound. -/
theorem paper_input (P : Plane) : xProfile B hb P =
    gamma B * min (max 0 ((atBase B hb).ψ (P 0))) (BinarySquare.padding ((B:ℝ)^20) (P 0,P 1)) := by
  rw [xProfile_formula, max_min_distrib_left]
  unfold BinarySquare.padding
  rw [max_eq_right (by positivity : 0 ≤ (B:ℝ)^20*max 0 (min (P 0-1) (2-P 0)))]

theorem doubled_base (P : Plane) :
    xProfile B hb P ≤ paidDepth B hb ((2:ℝ) • P)/2 := by
  have h := paid_base B hb ((2:ℝ) • P)
  rw [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h
  linarith

theorem doubled_gain (P : Plane) (l : 1+3*(atBase B hb).η ≤ P 0)
    (r : P 0 ≤ 2-3*(atBase B hb).η)
    (hv : gamma B * P 0 ≤ 2*P 1) (high : P 1 ≤ ((atBase B hb).T-1)*P 0) :
    xProfile B hb P + saving B hb * P 0 ≤ paidDepth B hb ((2:ℝ) • P)/2 := by
  have h := paid_saving B hb ((2:ℝ) • P)
  rw [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h
  simp only [PiLp.smul_apply,smul_eq_mul] at h
  linarith only [h (by linarith) (by linarith) (by linarith) (by linarith)]

def input (H : ℝ) (P : Plane) := max (xProfile B hb P - max (H * P 1) 0) 0

theorem actual_le {H : ℝ} (height : (B:ℝ)^5000 ≤ H) (P : Plane) :
    input B hb H P ≤ input B hb ((B:ℝ)^5000) P := by
  refine max_le_max (sub_le_sub_left ?_ _) le_rfl
  rcases le_total 0 (P 1) with h|h
  · exact max_le_max (mul_le_mul_of_nonneg_right height h) le_rfl
  rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (B:ℝ)^5000) h)]
  exact le_max_right ..

def flip (P : Plane) : Plane := !₂[P 0,-P 1]

/-- The subtraction in the price estimate at 2P reflects P vertically. -/
theorem reflected (P : Plane) :
    credit B hb ((2:ℝ) • P) = 2 * input B hb ((B:ℝ)^5000) (flip P) := by
  have hf : xProfile B hb (flip P) = xProfile B hb P := xProfile_congr B hb _ _ rfl
  rw [credit,refund,base,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0),input,hf,
    mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    mul_sub,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  simp only [PiLp.smul_apply,smul_eq_mul,mul_zero]
  change max (2*xProfile B hb P - max (_ * -(2*P 1)) 0) 0 =
    max (2*xProfile B hb P - max (2*((B:ℝ)^5000*(-P 1))) 0) 0
  rw [show (B:ℝ)^5000 * -(2*P 1) = 2*((B:ℝ)^5000*(-P 1)) by ring]

#print axioms paper_input
#print axioms doubled_base
#print axioms doubled_gain
#print axioms actual_le
#print axioms reflected
#print axioms UniformDigits.BinaryAccount.cone_price
#print axioms UniformDigits.BinaryAccount.direction_area
#print axioms UniformDigits.BinaryAccount.missed_area
#print axioms UniformDigits.BinaryAccount.strip_loss
#print axioms UniformDigits.BinaryAccount.account
end UniformDigits.FanSaving
end
