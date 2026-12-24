import RH.Digits.Arithmetic.BinaryBox
import RH.Digits.Tables.WeightTableFamily
import RH.Digits.Arithmetic.WeightParamsOutput

/-! Sum over both signs only after each retained pair has its uniform
bound. The positive branch uses the lane selected by the inverse permutation. -/
namespace UniformDigits.Weight.Table
open Finset BinaryBound BinaryBox
open BinaryCompute (Params Slot nx ny)

set_option exponentiation.threshold 800 in
private theorem signed_count (v : Params) : 2 * (nx v.B * ny v.B) ≤ v.B^762 := by
  change 2 * (v.B^371 * v.B^371) ≤ _
  rw [← pow_add, show (762:ℕ) = 20 + (371+371) from rfl, pow_add v.B 20]
  exact Nat.mul_le_mul_right _ ((BinaryCompute.B_two v).trans (Nat.le_self_pow (by decide) _))

private theorem pair_output (v : Params) (n : ℕ) (i : Raw v n)
    (b : Bool) (k : Slot v) (s : Fin n) :
    |(((rawTerms v n).answer b k s i).z : ℝ)| ≤ (2 : ℝ)^v.j * pairBound v := by
  let p := chosen b k s i
  have h := Nat.cast_le (α := ℝ) |>.mpr
    (Budget.z_le v (Pair.input v p) (Pair.fan v p) (Pair.ranges v p))
  rw [Nat.cast_natAbs,Int.cast_abs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

theorem corrected (v : Params) (n : ℕ) (l : Fin n) (i : Raw v n) :
    |((rawTerms v n).z l i : ℝ) / (2 : ℝ)^v.j| ≤ bound v := by
  have count : 2 * ((nx v.B * ny v.B : ℕ) : ℝ) ≤ (v.B : ℝ)^762 := by
    exact_mod_cast signed_count v
  have aux (b : Bool) (s : Fin n) :
      |∑ k : Slot v, (((rawTerms v n).answer b k s i).z : ℝ)| ≤
        ((nx v.B * ny v.B : ℕ) : ℝ) * ((2 : ℝ)^v.j * pairBound v) := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun k _ => pair_output v n i b k s).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
  rw [Terms.z,Terms.signed,Int.cast_sub,Int.cast_sum,Int.cast_sum,
    abs_div,abs_of_pos (by positivity : (0 : ℝ) < 2^v.j),div_le_iff₀ (by positivity)]
  refine (abs_sub _ _).trans
    ((add_le_add (aux true (i.1.π.symm l)) (aux false l)).trans ?_)
  rw [← two_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right count (by positivity)).trans ?_
  rw [bound]
  exact le_of_eq (by ring)

end UniformDigits.Weight.Table
