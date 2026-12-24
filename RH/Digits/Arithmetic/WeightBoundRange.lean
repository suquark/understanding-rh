import RH.Digits.Arithmetic.WeightParamsBounds
import RH.Digits.Parameters.WeightParams

/-! A common bound for the two row operations, and fixed bit budgets
for the two terminal cuts. -/

namespace UniformDigits.Weight.Budget
open OnePolynomial
variable (v : OneParameters.Input) {n : ℕ}

theorem row_exact (hn : 0 < n) :
    B v * rowSize v n = (G v * D v)^n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hk,rowSize,pow_succ,mul_left_comm,B,D]
  rw [mul_left_comm (v.Qrow^29),← pow_succ]

local notation "rows" => r v.m v.h

theorem terminal : T v rows = Cstar v ^ rows * G v ^ (rows - (v.h-1)) := by
  rw [T, ite_eq_left rfl]

theorem row_le (n : ℕ) : rowSize v n ≤ (G v * D v)^n := by
  cases n with
  | zero => simp [rowSize]
  | succ n =>
    rw [← row_exact v (Nat.succ_pos n)]
    exact Nat.le_mul_of_pos_left _ (B_pos v)

theorem den_nat : (2:ℕ)^Program.expo v = G v ^ rows := by
  rw [Program.expo, G, pow_mul]

private theorem cover : v.h-1 ≤ rows :=
  (Nat.sub_le ..).trans (v.h_le_m.trans v.row_bounds.1)

private theorem twice_lt : 2 * F v < Cstar v ^ 2 := by
  have h : F v ≤ D v := Nat.pow_le_pow_right (Qrow_pos v) (by decide)
  calc
    _ ≤ 2 * D v := Nat.mul_le_mul_left _ h
    _ < 4 * D v := Nat.mul_lt_mul_of_pos_right (by decide) (D_pos v)
    _ ≤ Cstar v := cstar_room v
    _ ≤ _ := Nat.le_self_pow (by decide) _

/-- In the later range the omitted powers pay for the terminal cut.
In the earlier range the remaining digits cover its spread. -/
theorem second_cap : leftSize v 1 < 2^(Program.expo v) * 2^(v.u/16) := by
  rw [leftSize, Tfinal, ite_eq_right (by decide),
    terminal, N, ite_eq_right (by decide), den_nat]
  have bound : Cstar v ^ (rows + 2) ≤ G v ^ (v.h-1) * 2^(v.u/16) := by
    by_cases hh : v.h = v.m
    · exact (late_ratio v hh).trans (Nat.le_mul_of_pos_right _ (by positivity))
    rw [v.endpoints.resolve_right hh,r_one,Nat.sub_self,pow_zero,one_mul]
    exact early_ceiling v (lt_of_le_of_ne v.h_le_m hh)
  calc
    _ = (2 * F v) * (Cstar v ^ rows * G v ^ (rows-(v.h-1))) := by ring
    _ < Cstar v ^ 2 * (Cstar v ^ rows * G v ^ (rows-(v.h-1))) :=
      Nat.mul_lt_mul_of_pos_right (twice_lt v) (Nat.mul_pos (pow_pos (Cstar_pos v) _)
        (pow_pos (G_pos v) _))
    _ = Cstar v ^ (rows+2) * G v ^ (rows-(v.h-1)) := by rw [pow_add]; ring
    _ ≤ _ := (Nat.mul_le_mul_right _ bound).trans_eq (by
      rw [mul_right_comm,← pow_add,Nat.add_sub_of_le (cover v)])

theorem Tfinal_le (a : ℕ) : Tfinal v a ≤ 2^v.Qrow := by
  by_cases ha : a = 0
  · rw [Tfinal, ite_eq_left ha]
    exact Nat.one_le_pow _ _ (by decide)
  have h : Program.expo v + v.u/16 ≤ v.m^2 := by
    have := v.length_le
    have := Program.expo_room v
    omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (h.trans (BinaryBound.room_m v)))
  rw [pow_add]
  refine le_trans ?_ (second_cap v).le
  rw [leftSize,Tfinal,ite_eq_right ha,Tfinal,ite_eq_right (by decide)]
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Nat.le_mul_of_pos_right _ (N_pos v 1))

/-- An ordinary row may exceed the terminal height. In the later range
the square of the denominator bounds every ordinary row. -/
theorem T_le (hn : n ≤ rows) : T v n ≤ 2^v.Qrow := by
  have upper := Tfinal_le v 1
  rw [Tfinal,ite_eq_right (by decide),terminal] at upper
  rw [T]
  split
  · rename_i h
    exact h.symm ▸ upper
  have hp := Nat.mul_pos (Cstar_pos v) (G_pos v)
  refine (row_le v n).trans ((Nat.pow_le_pow_left ?_ _).trans
    ((Nat.pow_le_pow_right hp hn).trans ?_))
  · rw [mul_comm (G v)]
    exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
      (cstar_room v))
  rw [mul_pow]
  by_cases late : v.h = v.m
  · have scale : Cstar v ^ rows ≤ G v ^ rows :=
      (Nat.pow_le_pow_right (Cstar_pos v) (Nat.le_add_right rows 2)).trans
        ((late_ratio v late).trans (Nat.pow_le_pow_right (G_pos v) (cover v)))
    refine (Nat.mul_le_mul_right _ scale).trans ?_
    rw [← den_nat,← pow_add,← two_mul]
    exact Nat.pow_le_pow_right (by decide) ((Program.expo_room v).le.trans
      (v.length_le.2.trans (BinaryBound.room_m v)))
  simpa only [v.endpoints.resolve_right late, Nat.sub_self, Nat.sub_zero] using upper

end UniformDigits.Weight.Budget
