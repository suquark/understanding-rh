import RH.Digits.Tables.BinaryComputeTable
import RH.Digits.Tables.WeightViewRaw
import RH.Digits.Comparison.BinaryBalancePaired
import RH.Digits.Comparison.BinaryFanPaidBudget
import RH.Digits.Parameters.WeightViewPeriod

/-!
Use the same weighted assignments for the horizontal bound and the
vertical copy estimate. Both follow from the table paid at one period.
-/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified PriceDescent.Window
open Filter Certified Certified.Watch NumberField Thermal.Witness
open scoped Classical

namespace UniformDigits.Whole.Paid
open BinaryCompute (Params Index atPosition B_pos)
open Weight.Table (rawView rawMore)
open BinaryBalance (branchError pair_count direct)
open BinaryFanPaid (budget)
open UniformPrice (c)
open OnePeriod (block)

set_option exponentiation.threshold 6000
set_option maxRecDepth 4000

theorem start (d : Params) (n : ℕ) :
    (BinaryInitial.start n (BinaryCompute.controllerHeight d)).comap
      (fun i : Weight.Table.Raw d n => i.1.core) ≤ rawMore d n :=
  fun _ _ _ h => BinaryView.origin_le d n h.1.1

theorem high (d : Params) (n : ℕ) :
    (rawMore d n).center.Holds (BinaryCompute.controllerHeight d • !₂[0,1]) (fun i => i.1.Y) :=
  BinaryInitial.top_hold.pull_center ((start d n).trans (rawMore d n).le_center)

private theorem numeric {B : ℝ} (hB : 16 ≤ B) :
    3/B^5000 + 2*(1/B^200 + 1/(B^121)^2) + 2/B^4258 + 1/B^5000 ≤ 5/B^200 := by
  have hp : 1 ≤ B := le_trans (by norm_num) hB
  have hb := zero_lt_one.trans_le hp
  have word : 1/B^5000 ≤ 1/B^4258 := one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ hp (by decide))
  have tail : 1/(B^121)^2 ≤ 1/B^200 := by
    rw [← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp (by decide))
  have gap : (6:ℝ) ≤ B^4058 :=
    (show (6:ℝ) ≤ B by linarith).trans (le_self_pow₀ hp (by decide))
  have fit : 6/B^4258 ≤ 1/B^200 := by
    rw [div_le_div_iff₀ (pow_pos hb _) (pow_pos hb _), one_mul,
      show (4258:ℕ) = 4058+200 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right gap (pow_nonneg hb.le _)
  simp only [div_eq_mul_inv] at word tail fit ⊢
  linarith only [word, tail, fit]

/-- The omitted sectors of the two words cost at most 4/B^200 per lane.
The two lists of B^742 pairs and all remaining splits together use at
most another 1/B^200. -/
theorem raw_budget (d : Params) (n : ℕ) :
    BinaryFanPaid.err d n + branchError d n + n/(d.B:ℝ)^5000 ≤ 5*n/(d.B:ℝ)^200 := by
  rw [BinaryFanPaid.err, BinaryFanPaid.copyErr, pair_count]
  have step := mul_le_mul_of_nonneg_left
    (numeric (B:=(d.B:ℝ)) (by exact_mod_cast d.precision_min)) (Nat.cast_nonneg (α:=ℝ) n)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity : 0 ≤ 2*(n:ℝ)) UniformPrice.c_bounds.2.le)
    (by positivity : 0 ≤ 1/(d.B:ℝ)^200 + 1/((d.B:ℝ)^121)^2)
  unfold UniformPrice.c at h
  simp only [div_eq_mul_inv] at step h ⊢
  linarith only [step,h]

end UniformDigits.Whole.Paid
