import RH.Primes.Tests.BinaryEndBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An integer starting index for the excess needed by the first
exchange. The estimate uses log 2 ≥ 1/2. No logarithm needs to be
rounded in order to compute this threshold. -/

open Disk.Binary Filter Real
namespace BinaryExchange

def firstIndex (J a : ℕ) : ℕ := max 5 (a / (8*J) + 1)

structure Bounds (J t a : ℕ) : Prop where
  pos : 1 ≤ t
  base : 32 ≤ b t
  log_large : 1 ≤ log (m J t)
  height : (a:ℝ) ≤ 16 * log (m J t)
  fits : a ≤ m J t
  positions : 2*(m J t + a) ≤ m J t * (b t)^2

theorem at_index {J t a : ℕ} (hJ : 100000 ≤ J) (ht : firstIndex J a ≤ t) :
    Bounds J t a := by
  have jt : 5 ≤ t := le_trans (le_max_left _ _) ht
  have bj : 32 ≤ b t := Nat.pow_le_pow_right (by decide : 0 < 2) jt
  have jp : 0 < J := by omega
  have ht' : a/(8*J) < t := le_trans (le_max_right _ _) ht
  have bound : a < t*(8*J) := (Nat.div_lt_iff_lt_mul (by positivity)).mp ht'
  have mlarge : 1024 ≤ m J t :=
    le_trans (Nat.pow_le_pow_left bj 2)
      (Nat.pow_le_pow_right (b_pos _) (show 2 ≤ J by omega))
  have logtwo : 1/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have hl : (t:ℝ)*(8*J) ≤ 16 * log (m J t) := by
    rw [m,b,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,log_pow,log_pow]
    have h := mul_le_mul_of_nonneg_left logtwo
      (show 0 ≤ (t:ℝ)*J by positivity)
    linarith only [h]
  have enough : (a:ℝ) ≤ 16 * log (m J t) :=
    le_trans (by exact_mod_cast bound.le : (a:ℝ) ≤ (t:ℝ)*(8*J)) hl
  have lp : 1 ≤ log (m J t) := by
    have floor : (16:ℝ) ≤ t*(8*(J:ℝ)) := by
      exact_mod_cast (le_trans (by decide : 16 ≤ 5*(8*1))
        (Nat.mul_le_mul jt (Nat.mul_le_mul_left _ jp)))
    linarith only [floor,hl]
  have au : a ≤ m J t := by
    have big : (1024:ℝ) ≤ m J t := by exact_mod_cast mlarge
    have sqrt : 32 ≤ Real.sqrt (m J t) := Real.le_sqrt_of_sq_le (by linarith only [big])
    have lg := Real.log_le_self (Real.sqrt_nonneg (m J t))
    rw [Real.log_sqrt (by positivity)] at lg
    have sq := Real.sq_sqrt (by positivity : 0 ≤ (m J t:ℝ))
    have h := mul_le_mul_of_nonneg_right sqrt (Real.sqrt_nonneg (m J t))
    have ar : (a:ℝ) ≤ m J t := by linarith only [enough,lg,sq,h]
    exact_mod_cast ar
  refine ⟨by omega,bj,lp,enough,au,?_⟩
  have b4 : 4 ≤ (b t)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ b t) 2
  exact le_trans (show 2*(m J t + a) ≤ m J t * 4 by omega) (Nat.mul_le_mul_left _ b4)

end BinaryExchange
