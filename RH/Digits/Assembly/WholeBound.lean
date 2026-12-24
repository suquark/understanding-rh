import RH.Digits.Assembly.WholeBase
import RH.Digits.Assembly.WholeBoundSum
import RH.Digits.Arithmetic.WeightParamsBox

/-! Bound the signed sum independently of the new choices at the two ends.
The quotient at the destination uses the high part of the first residue
and the signed quotient of the dividend by 2^N. -/
namespace UniformDigits.Whole
open BinaryCompute

variable (v : Params) (n : ℕ)

theorem z_bound (hP : 2^128 ≤ v.P) (j : Index v) (l : Fin n) (i : Weight.Table.Raw (atPosition v j) n) :
    Real.log (max 1 |(z v n j l i : ℝ) / 2^j.val|) ≤ UniformPrice.u v.N v.P j.val / 4 :=
  BinaryBox.height_log (atPosition v j) hP (Weight.Table.corrected _ n l i)

theorem Z_bound (hP : 2^128 ≤ v.P) (l : Fin n) (e : Base v n) :
    |Z v n l e| < (2 : ℤ)^(v.N+v.P-1) :=
  sum_bound (m := v.m) (N := v.N) (P := v.P) (by have := v.budget; omega)
    ((by decide : 8 ≤ 64).trans v.precision) (fun j => z v n j l (e j))
    (fun j => z_bound v n hP j l (e j))

theorem y_range (l : Fin n) (i : Assign v n) :
    0 ≤ y v n l i ∧ y v n l i < (2 : ℤ)^(v.m+v.a) :=
  ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩

def quotientLow (l : Fin n) (i : Assign v n) : ℤ := U v n l i / 2^(v.m+v.a)

theorem quotientLow_range (l : Fin n) (i : Assign v n) :
    0 ≤ quotientLow v n l i ∧ quotientLow v n l i < (2 : ℤ)^(v.N-(v.m+v.a)) := by
  unfold quotientLow U
  refine ⟨Int.ediv_nonneg (Int.emod_nonneg _ (by positivity)) (by positivity),
    (Int.ediv_lt_iff_lt_mul (by positivity)).mpr ?_⟩
  rw [← pow_add, Nat.sub_add_cancel (by have := v.budget; omega)]
  exact Int.emod_lt_of_pos _ (by positivity)

/-- Translate the signed high quotient to a nonnegative label. -/
def carryCode (l : Fin n) (i : Assign v n) : ℤ := dividend v n l i / 2^v.N + 2^(v.P+1)

theorem carryCode_range (hP : 2^128 ≤ v.P) (l : Fin n) (i : Assign v n) :
    0 ≤ carryCode v n l i ∧ carryCode v n l i < (2 : ℤ)^(v.P+2) := by
  have hz := abs_lt.mp ((Z_bound v n hP l (old v n i)).trans_le
    (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (Nat.sub_le _ _)))
  rw [pow_add] at hz
  have hv : 0 ≤ V v n l i ∧ V v n l i < (2:ℤ)^v.N :=
    ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
  have hM : (2:ℤ)^v.N ≤ 2^v.N * 2^v.P :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have h : 0 < (2:ℤ)^v.N := by positivity
  have lo : -(2:ℤ)^(v.P+1) ≤ dividend v n l i / 2^v.N := by
    apply (Int.le_ediv_iff_mul_le h).mpr
    rw [pow_succ, dividend]
    linarith only [hz.1,hv.2,hM]
  have hi : dividend v n l i / 2^v.N < (2:ℤ)^(v.P+1) := by
    apply (Int.ediv_lt_iff_lt_mul h).mpr
    rw [pow_succ, dividend]
    linarith only [hz.2,hv.1,h,hM]
  unfold carryCode
  rw [pow_succ _ (v.P+1)]
  omega

end UniformDigits.Whole
