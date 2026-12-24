import RH.Digits.Arithmetic.WeightBoundRange

/-! Both retained labels are signed differences of two bounded choices. -/
namespace UniformDigits.Weight.Budget
open BinaryBound (pairBound)
variable (v : OneParameters.Input)

private theorem fan_price : leftSize v 0 + 1 ≤ v.B^100000000 := by
  have lift {B k l : ℕ} (hp : 0 < B) (h : k+1 ≤ l) : B * B^k ≤ B^l := by
    rw [←pow_succ']
    exact Nat.pow_le_pow_right hp h
  have hp : 0 < v.B := lt_of_lt_of_le (by decide) v.precision_min
  have h4 : 4 ≤ v.B := (by decide : 4 ≤ 16).trans v.precision_min
  have hn := N_pos v 0
  rw [leftSize,Tfinal,ite_eq_left rfl]
  calc
    _ ≤ 4 * N v 0 := by omega
    _ ≤ v.B * N v 0 := Nat.mul_le_mul_right _ h4
    _ ≤ _ := by
      rw [N,ite_eq_left rfl,←pow_mul]
      exact lift hp (by decide)

theorem z_le (w : OneCompute.Input) (t : OneCompute.Fan) (ht : LeftRanges v w t) :
    (Program.run v w t).z.natAbs ≤ 2^v.j * pairBound v := by
  have e := Nat.mul_le_mul_left (2^(v.j-Program.expo v)) (ht.2.trans (second_cap v)).le
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (Program.affordable v)] at e
  change ((2:ℤ)^v.j * Program.f t - 2^(v.j-Program.expo v) * Program.e v w t).natAbs ≤ _
  refine (Int.natAbs_sub_le ..).trans ?_
  simp only [Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs = 2 by decide]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ ht.1.le) e).trans ?_
  rw [← Nat.mul_add]
  refine Nat.mul_le_mul_left _ ?_
  calc
    _ ≤ leftSize v 0 * 2^(v.u/16) + 2^(v.u/16) :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _
    _ = (leftSize v 0 + 1) * 2^(v.u/16) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (fan_price v)

end UniformDigits.Weight.Budget
