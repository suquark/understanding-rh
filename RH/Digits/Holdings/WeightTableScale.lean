import RH.Digits.Arithmetic.WeightBoundDefs
import RH.Digits.Comparison.BinaryFanPaidInput

/-! Both cuts use the same output length for the three pieces of the
base. The row length also serves the two pieces of the final error. -/
noncomputable section
namespace UniformDigits.Weight.Table
open BinaryCompute (Params Slot B_pos)
open BinaryChoice (layout rowLength)
variable (v : Params)

def outLength (a : ℕ) : ℕ :=
  if a = 0 then (v.B^5000)^14 else rowLength v

theorem row_length : rowLength v ^ 2 = Budget.F v :=
  BinaryChoice.row_length v

theorem out_length (a : ℕ) : outLength v a ^ 2 = Budget.N v a := by
  rw [outLength, Budget.N]
  split
  · rw [← pow_mul]
  · exact row_length v

set_option exponentiation.threshold 6000 in
theorem out_ge (a : ℕ) : OneFan.strength (layout v) a ≤ (outLength v a : ℝ) := by
  by_cases ha : a = 0
  · rw [OneFan.strength, outLength, ite_eq_left ha, ite_eq_left ha]
    change (v.B:ℝ)^5000 ≤ _
    rw [← Nat.cast_pow]
    apply Nat.cast_le.mpr
    exact le_self_pow₀ (pow_pos (B_pos v) 5000) (by decide)
  · rw [OneFan.strength, outLength, ite_eq_right ha, ite_eq_right ha]
    exact BinaryChoice.row_ge v

abbrev geo (b : Bool) (k : Slot v) : BinaryChoice.Geometry (layout v) :=
  { BinaryFanPaid.geo v b k with
    out := fun a => outLength v a
    out_ge := fun a _ => out_ge v a }

end UniformDigits.Weight.Table
