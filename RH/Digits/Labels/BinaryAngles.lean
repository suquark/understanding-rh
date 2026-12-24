-- Modified for the v2 source cleanup. See NOTICE.
import RH.Digits.Arithmetic.Defs
import Mathlib.NumberTheory.NumberField.Basic
import RH.Digits.Parameters.BinaryBoundParams
import RH.Digits.Fans.BinaryComputeSeed
import RH.Digits.Parameters.UniformPrice

/-! Sum the actual integer letters at all ranks on one side. At an
open sector only its own summand can lack support. Each interval of this position
uses the same sum and the same size bound. -/
namespace UniformDigits.BinaryAngles
open BinaryCompute NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
noncomputable section

variable (v : Params) (n : ℕ)

set_option exponentiation.threshold 400 in
theorem rank_count : Fintype.card (Rank v) ≤ v.m^38003 := by
  change Fintype.card (Fin (bins v.B + 2)) ≤ _
  rw [Fintype.card_fin, bins, nx]
  have hu : v.B^371 ≤ v.m^38000 := by
    have h := Nat.pow_le_pow_left v.precision_upper 380
    rw [← pow_mul, show 100 * 380 = 38000 by decide] at h
    exact (Nat.pow_le_pow_right (B_pos v) (by decide : 371 ≤ 380)).trans h
  have room {m t z : ℕ} (hm : 2 ≤ m) (hp : 0 < z) (hz : z ≤ m^t) :
      2*z + 1 + 2 ≤ m^(t+3) := by
    rw [pow_add]
    exact (show 2*z + 1 + 2 ≤ m^t * 8 by omega).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 3))
  have h := room (t := 38000) (v.q_two.trans v.q_le_m) (Nat.pow_pos (B_pos v)) hu
  rw [show 38000 + 3 = 38003 by decide] at h
  exact h

/-- There are two lists of B^371 selected ranks and three omissions.
The rank count fits in 38003 H bits. Together with the bit and the
mask this fits in the common allowance b. -/
theorem signal_limit : Fintype.card (Rank v) * (2 * v.Γ) ≤ 2^(v.b-1) := by
  refine (Nat.mul_le_mul_right _ (rank_count v)).trans ?_
  rw [v.digits, OneParameters.Input.Γ, v.binary, ← pow_mul, ← pow_succ', ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm (v.J * v.t)]
  have := Nat.mul_pos v.J_pos v.t_pos
  have := v.bit_budget
  unfold OneParameters.Input.ν
  omega

theorem width {K : Type} [Field K] [NumberField K] (l : Fin n) (s : Seed v n) :
    WidthLE ((s.signal l : ℤ) : 𝓞 K) ((v.b:ℝ)-1) := by
  have limit (k : Rank v) : |s.component l k| ≤ (↑(2 * v.Γ) : ℤ) := by
    have h : (s.mask k l).val < v.Q := by
      rw [OneParameters.Input.Q, v.binary]
      exact ZMod.val_lt _
    have hΓ : 0 < v.Γ := Nat.pow_pos v.q_pos
    have hu := h.trans_le (Nat.le_of_dvd hΓ v.Q_dvd)
    have ht := ZMod.val_lt (s.firstBit l k)
    have bit : (s.firstBit l k).val = 0 ∨ (s.firstBit l k).val = 1 := by omega
    rw [Seed.component,Seed.masked,abs_le]
    rcases bit with h|h <;> rw [h] <;> push_cast <;> omega
  have bound : |s.signal l| ≤ (2:ℤ)^(v.b-1) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => limit k)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h.trans (by exact_mod_cast signal_limit v)
  intro σ
  rw [map_intCast,Complex.norm_intCast]
  refine le_trans (by exact_mod_cast bound : |(s.signal l : ℝ)| ≤ (2:ℝ)^(v.b-1)) ?_
  rw [← Real.log_le_iff_le_exp (by positivity : 0 < (2:ℝ)^(v.b-1)), Real.log_pow]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) UniformPrice.c_bounds.2.le).trans_eq
    (by rw [Nat.cast_sub v.b_pos,Nat.cast_one])

end
end UniformDigits.BinaryAngles
