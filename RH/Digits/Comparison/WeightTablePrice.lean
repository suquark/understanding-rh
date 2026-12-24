import RH.Digits.Splitting.BinaryBoundPrice
import RH.Digits.Holdings.WeightTableScale
import RH.Digits.Arithmetic.WeightBoundRange

/-! A single quantitative estimate covers every split. At both truncations
the two cuts of xy use precision B^5000. Ordinary rows and both cuts
of the final input use the same larger distance and error allowance. -/

namespace UniformDigits.Weight.Table
open BinaryCompute (Params B_pos)
open BinaryChoice (rowLength layout tips strength_cast strength_le_scale)
open BinaryBound (tips_pay floor_row)
open Budget (T_pos T_le F F_pos N Tfinal Tfinal_pos Tfinal_le)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell)
open scoped Classical
noncomputable section

variable {T : ℕ} {u : Plane}

theorem row_pay (v : Params) (S : Finset Plane) (hu : u ≠ 0)
    (n : ℕ) (hn : n ≤ OnePolynomial.r v.m v.h) :
    let A := tips (rowLength v) (layout v).layout.Z u
    let B := tips (rowLength v) (layout v).layout.Z (-u)
    let t := Budget.T v n
    let M := 2 * t * F v
    (Cell.hull (S ∪ A)).width * Real.log M +
      ((Cell.hull (S ∪ B)).width - (Cell.hull S).width) * Real.log ((M : ℝ) + 2 * t) ≤
      (Cell.hull ((S ∪ A) ∪ B)).width * Real.log M + 1 / (v.Qrow : ℝ) / 4 := by
  have ht := T_pos v n
  have hh : Budget.T v n ≤ 3 * Budget.T v n * F v :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (Nat.le_mul_of_pos_right _ (F_pos v))
  have h := tips_pay S hu ((by decide : 4 ≤ 192).trans (floor_row v)) (L := rowLength v) rfl (row_length v)
    (strength_le_scale v) (Budget.Qrow_pos v) le_rfl
    ht (T_le v hn) ht hh
  rw [strength_cast] at h
  exact h

set_option exponentiation.threshold 6000 in
theorem out_pay (v : Params) (a : ℕ) (S : Finset Plane) (hu : u ≠ 0)
    (ht : 0 < T) (htop : T ≤ 3 * Tfinal v a * N v a) :
    let A := tips (outLength v a) (OneFan.strength (layout v) a) u
    let B := tips (outLength v a) (OneFan.strength (layout v) a) (-u)
    let M := 2 * T * N v a
    (Cell.hull (S ∪ A)).width * Real.log M +
      ((Cell.hull (S ∪ B)).width - (Cell.hull S).width) * Real.log ((M : ℝ) + 2 * T) ≤
      (Cell.hull ((S ∪ A) ∪ B)).width * Real.log M +
        (if a = 0 then 1 / (v.B : ℝ) ^ 5000 else 1 / (v.Qrow : ℝ)) / 4 := by
  by_cases ha : a = 0
  · subst a
    have h4 := ((by decide : 4 ≤ 16).trans v.precision_min).trans
      (le_self_pow₀ (B_pos v) (by decide : (5000:ℕ) ≠ 0))
    have h := tips_pay S hu h4 (L := outLength v 0) rfl (out_length v 0)
      le_rfl (pow_pos (B_pos v) 5000) (Nat.pow_le_pow_right (B_pos v) (by decide))
      (Tfinal_pos v 0) (by rw [Tfinal, ite_eq_left rfl]; exact Nat.one_le_pow _ _ (by decide)) ht htop
    simpa only [OneFan.strength, ite_true, Nat.cast_pow] using! h
  · have hl : outLength v a = v.Qrow^14 := by
      rw [outLength, ite_eq_right ha]; rfl
    have h := tips_pay S hu ((by decide : 4 ≤ 192).trans (floor_row v)) hl (out_length v a) (strength_le_scale v)
      (Budget.Qrow_pos v) le_rfl
      (Tfinal_pos v a) (Tfinal_le v a) ht htop
    rw [strength_cast] at h
    simpa only [OneFan.strength, ite_eq_right ha] using! h

end
end UniformDigits.Weight.Table
