-- Modified for the v2 source cleanup. See NOTICE.
import RH.Digits.Rows.WeightCore

/-! The final denominator is Γ to the power r. -/
namespace UniformDigits.Weight.Program
open OnePolynomial
variable (v : OneParameters.Input)

theorem ν_early (hh : v.h = 1) : v.ν = 1 := by
  have := Nat.mul_pos v.J_pos v.t_pos
  rw [OneParameters.Input.ν,hh,min_eq_left (by omega)]

theorem gamma_eq : gamma v = (v.Γ : ℤ) := by
  simp [gamma,OneParameters.Input.Γ,v.binary]

theorem expo_early (hh : v.h = 1) : expo v = v.m := by
  simp [expo,ν_early v hh,hh]

theorem expo_room : 2 * expo v < v.N := by
  have hr : r v.m v.h ≤ 5*v.m := by
    have := v.row_bounds.2.1
    have := v.h_le_m
    omega
  have hb : 10*v.ν < v.b := by
    have := v.bit_budget
    unfold OneParameters.Input.ν
    omega
  calc
    _ ≤ 2 * (v.ν * (5*v.m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)
    _ = v.m * (10*v.ν) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (hb.trans_le (le_self_pow₀ v.b_pos (by decide))) v.m_pos

theorem affordable : expo v ≤ v.j := by
  by_cases h : 2*v.j < v.N
  · rw [expo_early v (by rw [v.h_eq,ite_eq_left h])]
    exact v.start
  · have := expo_room v
    omega

theorem den_eq : den v = gamma v ^ (r v.m v.h) := by
  rw [den,expo,pow_mul,gamma]

theorem den_scale : (2 : ℤ)^(v.j - expo v) * den v = (2 : ℤ)^v.j := by
  rw [den,← pow_add,Nat.sub_add_cancel (affordable v)]

end UniformDigits.Weight.Program
