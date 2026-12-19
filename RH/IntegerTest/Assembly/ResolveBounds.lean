import RH.Digits.Slot.SignalEntry
import RH.Digits.Arithmetic.RatBlock
import RH.Digits.Corrections.Terminal.LinkAssembly

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Envelope Unified Setting FiniteRows Unified.Observation Thermal.Witness
open DigitSum Resonance
open ResidueGrowth
namespace ResidueGrowth.Ordinary

theorem limits {Q : DigitPrime ℚ} {sa : ScaleParams} {A : ℕ}
    (hq : Q.q = q) (s : Scale Q.q sa) (hb : s.b = base sa.J A) :
    LowSensors.lowCut Q.q sa.J (100*digitExponent+3) ≤ s.b ∧
    High.baseCut A sa.J ≤ s.b ∧
    High.expCut A (Module.finrank ℚ ℚ) (totalWidth Q.q pad 43) ≤ s.u ∧
    2 * 43 ≤ s.m := by
  have hj : 0 < sa.J := lt_of_lt_of_le (by decide : 0 < 100000) sa.J_large
  have pow : s.b = Q.q ^ start sa.J A := by rw [hb,hq]; rfl
  have level : s.u = start sa.J A*sa.J := by
    apply Nat.pow_right_injective Q.prime_q.one_lt
    change Q.q ^ s.u = Q.q ^ (start sa.J A*sa.J)
    rw [← s.m_pow,s.m_eq,pow,pow_mul]
  obtain ⟨_,lo,hi,large,_⟩ := ready sa.J A
  have budget := reaches sa.J A
  rw [max_eq_left hj,Nat.mul_comm sa.J] at budget
  rw [Module.finrank_self,s.m_eq,hb,level,hq]
  exact ⟨lo,hi,budget,large.trans (Nat.le_self_pow hj.ne' _)⟩

theorem charge_cap (Q : DigitPrime ℚ) (hv : Initial.height Q ≤ (43:ℕ)) (a : ℕ) :
    (a:ℝ)*Q.c + Q.C ≤ (totalWidth Q.q a 43 : ℝ) := by
  have hw := (Initial.height_ge Q).trans hv
  rw [totalWidth,Nat.cast_add,DigitPrime.c,digitCost,Module.finrank_self,Nat.cast_one,div_one]
  refine add_le_add ?_ (by linarith only [hw,Q.c_pos])
  push_cast
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (Tally.bits Q.q Q.prime_q.pos).trans
    (mul_le_of_le_one_right (by positivity) (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))

theorem inner {sa : ScaleParams} {A : ℕ} (ha : 0 < A) (hc : sa.c = 1/(2*A)) :
    ((1/(16000*A):ℚ):ℝ) = (High.radius sa).inner / 2 := by
  have small : sa.c / 4 ≤ 1/4 := by
    rw [hc]
    gcongr
    have : 1 ≤ (A:ℝ) := by exact_mod_cast ha
    exact div_le_self (by norm_num) (by linarith)
  change _ = min (1/4) (sa.c / 4) / 1000 / 2
  rw [min_eq_right small,hc]
  push_cast
  field_simp
  ring

end ResidueGrowth.Ordinary
end
