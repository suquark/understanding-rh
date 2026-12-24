import RH.Digits.Arithmetic.WeightBoundDefs

/-! Each step in the power of Qrow pays for a prescribed operation. -/
namespace UniformDigits.Weight.Budget
open OnePolynomial
variable (v : OneParameters.Input)

theorem twice_F : 2 * F v ≤ B v := by
  rw [B,pow_succ']
  exact Nat.mul_le_mul_right _ (le_trans (by decide) (BinaryBound.floor_row v))

theorem cost_le : 3 * (r v.m v.h)^2 * v.Q * B v ≤ D v := by
  have h : 3 * (r v.m v.h)^2 * v.Q ≤ v.Qrow := by
    calc
      _ ≤ 3 * (4*v.m)^2 * v.m^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v.row_bounds.2.1.le _))
          (BinaryBound.Q_range v).2
      _ = 48 * v.m^4 := by ring
      _ ≤ v.m^5 := (Nat.mul_le_mul_right _
        (le_trans (by decide) (BinaryBound.floor_m v))).trans_eq (pow_succ' v.m 4).symm
      _ ≤ _ := v.pow_row (by decide)
  rw [D,pow_succ' v.Qrow 29]
  exact Nat.mul_le_mul_right _ h

theorem cstar_room : 4 * D v ≤ Cstar v := by
  have h := (by decide : 4 ≤ 192).trans (BinaryBound.floor_row v)
  rw [Cstar,show (32:ℕ) = 2+30 by decide,pow_add]
  exact Nat.mul_le_mul_right _ (h.trans (le_self_pow₀ (Qrow_pos v) (by decide)))

private theorem scale_pow : Cstar v = 2 ^ (64000000 * (v.J*v.t)) := by
  rw [Cstar, OneParameters.Input.Qrow, v.binary, ← pow_mul,
    Nat.mul_right_comm (2000000:ℕ)]

/-- In the later range the omitted powers of A give enough factors for both cuts. -/
theorem late_ratio (hh : v.h = v.m) :
    Cstar v ^ (r v.m v.h + 2) ≤ G v ^ (v.h - 1) := by
  have hr : r v.m v.h + 2 ≤ 8 * (v.h - 1) := by
    have := v.q_two.trans v.q_le_m
    rw [hh,r_self v.m_pos]
    omega
  have hG : G v = Cstar v ^ 8 := by
    rw [G,v.ν_late hh,scale_pow,← pow_mul,Nat.mul_right_comm (64000000:ℕ)]
  rw [hG,← pow_mul]
  exact Nat.pow_le_pow_right (Cstar_pos v) hr

theorem early_ceiling (hh : v.h < v.m) : Cstar v ^ (v.m + 2) ≤ 2^(v.u/16) := by
  rw [scale_pow,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_div_iff_mul_le (by decide : 0 < 16) |>.mpr
  have t : (64000000 * (v.J*v.t)) * (v.m+2) * 16 ≤ v.m * v.b := by
    calc
      _ ≤ (64000000 * (v.J*v.t)) * (2*v.m) * 16 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by have := BinaryBound.floor_m v; omega))
      _ = v.m * (2048000000 * (v.J*v.t)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by have := v.bit_budget; omega)
  have h : 2 * (v.m * v.b) ≤ v.N := by
    rw [OneParameters.Input.N,sq,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (v.q_two.trans v.q_le_b))
  have := v.early hh
  unfold OneParameters.Input.u
  omega

end UniformDigits.Weight.Budget
