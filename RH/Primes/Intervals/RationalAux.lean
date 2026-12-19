import RH.Digits.Comparison.ComparisonOn
import RH.Digits.Recovery.Circuits.Foundation
import RH.Primes.Intervals.IntegerBertrand

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open NumberField Real

/-- Test the integers strictly after Y in order. Bertrand bounds the last test. -/
def auxiliaryPrime (Y : ℕ) (hY : 0 < Y) : {p : ℕ // p.Prime ∧ Y < p ∧ p ≤ 2 * Y} :=
  have h : ∃ j : ℕ, (Y+1+j).Prime ∧ Y+1+j ≤ 2*Y := by
    obtain ⟨p,hp,l,r⟩ := IntegerBertrand.exists_prime Y hY.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show Y+1 ≤ p from l)
    exact ⟨j,hp,r⟩
  ⟨Y+1+Nat.find h,(Nat.find_spec h).1,
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..),(Nat.find_spec h).2⟩

def rational_auxiliary (Q : DigitPrime ℚ) {V : ℕ} (hV : Resonance.Initial.height Q ≤ V)
    (m : ℕ) (hm : 2*V ≤ m) : AuxSupply Q m := by
  have hv : 0 < V := by exact_mod_cast (Resonance.Initial.height_pos Q).trans_le hV
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  obtain ⟨p,hp,lo,hi⟩ := auxiliaryPrime (Q.q^(5*m)) (pow_pos Q.q_pos _)
  refine ⟨⟨p,hp⟩,lo.le,?_⟩
  have qpos := Q.q_pos
  have hu := log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hi : (p:ℝ) ≤ 2 * Q.q^(5*m))
  rw [log_mul (by norm_num) (by positivity), log_pow] at hu
  push_cast at hu
  unfold Resonance.Initial.height at hV
  rw [DigitPrime.c,digitCost,Module.finrank_self,Nat.cast_one,div_one] at hV
  have h : 2 * (V:ℝ) ≤ m := by exact_mod_cast hm
  have hq : 5 * log Q.q + log 2 ≤ 3 * (V:ℝ) := by
    linarith [Q.C_pos,log_natCast_nonneg Q.q,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  linarith only [hu, mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg m), sq_nonneg (m:ℝ),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m),
    le_mul_of_one_le_left (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) hm1]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
