import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
Translating the flat polynomial at the two bits gives an exact identity
for any integer coefficient sequence.
-/

namespace UniformDigits.Flat

noncomputable section
open Polynomial Finset

def r (K : ℕ) : ℕ := 2 * K - 1

def term (N a : ℕ) : ℤ[X] :=
  C (N.choose a : ℤ) * (X ^ a * (1 - X) ^ (N - a))

def P (K : ℕ) : ℤ[X] := ∑ a ∈ Ico K (r K + 1), term (r K) a

def b (K i : ℕ) : ℤ := (P K).coeff i

def bStar (d : ℤ) (i : ℕ) : ℤ := (1 + (-1) ^ i) * d - 1

/-- At zero in (3), take c i = C_i(0) to obtain S_n(0). -/
def S (d : ℤ) (c : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range (n + 1), (n.choose i : ℤ) * d ^ (n - i) * c i

variable {K i : ℕ}

theorem low (hi : i < K) : b K i = 0 := by
  rw [b, P, finsetSum_coeff]
  refine sum_eq_zero fun a ha => ?_
  have hia := hi.trans_le (mem_Ico.mp ha).1
  rw [term, coeff_C_mul, coeff_X_pow_mul', ite_eq_right hia.not_ge, mul_zero]

theorem degree_bound (K : ℕ) : (P K).natDegree ≤ r K := by
  refine natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
  have ha' := Nat.le_of_lt_succ (mem_Ico.mp ha).2
  have hX : (1 - X : ℤ[X]).natDegree ≤ 1 := by
    simpa using natDegree_sub_le (1 : ℤ[X]) X
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  simpa only [mul_one, Nat.add_sub_of_le ha'] using
    add_le_add (natDegree_X_pow_le (R := ℤ) a) (natDegree_pow_le_of_le (r K - a) hX)

theorem power_basis (K : ℕ) :
    P K = ∑ i ∈ Ico K (r K + 1), C (b K i) * X ^ i := by
  refine ((P K).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (degree_bound K))).trans ?_
  rw [← sum_range_add_sum_Ico _ (show K ≤ r K + 1 by unfold r; omega)]
  have hz : ∑ i ∈ range K, C (b K i) * X ^ i = 0 :=
    sum_eq_zero fun i hi => by rw [low (mem_range.mp hi), C_0, zero_mul]
  rw [show (∑ i ∈ range K, C ((P K).coeff i) * X ^ i) = 0 from hz, zero_add]
  rfl

/-- The change a ↦ r - a interchanges the upper and lower halves
of the binomial expansion of (X + (1 - X)) ^ r. -/
theorem complement (hK : 0 < K) : (P K).comp (1 - X) = 1 - P K := by
  have flip (a : ℕ) (ha : a ∈ Ico K (r K + 1)) :
      (term (r K) a).comp (1 - X) = term (r K) (r K - a) := by
    have ha' := Nat.le_of_lt_succ (mem_Ico.mp ha).2
    simp only [term, mul_comp, C_comp, pow_comp, X_comp, sub_comp, one_comp,
      sub_sub_cancel, Nat.choose_symm ha', Nat.sub_sub_self ha']
    rw [mul_comm ((1 - X : ℤ[X]) ^ a)]
  have middle : r K + 1 - K = K := by unfold r; omega
  rw [eq_sub_iff_add_eq, P, Polynomial.sum_comp, sum_congr rfl flip,
    sum_Ico_reflect _ K (le_refl (r K + 1)), Nat.sub_self, middle,
    Nat.Ico_zero_eq_range, sum_range_add_sum_Ico _ (by unfold r; omega)]
  calc
    _ = (X + (1 - X) : ℤ[X]) ^ r K := by
      rw [add_pow]
      refine sum_congr rfl fun a _ => ?_
      rw [term, C_eq_natCast, mul_comm]
    _ = 1 := by rw [add_sub_cancel, one_pow]

theorem translate_one (hK : 0 < K) :
    (P K).comp (X + 1) = 1 - (P K).comp (-X) := by
  have H := congrArg (fun f : ℤ[X] => f.comp (-X)) (complement hK)
  rw [add_comm X]
  simpa only [comp_assoc, sub_comp, one_comp, X_comp, sub_neg_eq_add] using H

private theorem neg_coeff (p : ℤ[X]) (i : ℕ) :
    (p.comp (-X)).coeff i = p.coeff i * (-1) ^ i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n a =>
    rw [monomial_comp, neg_pow, ← C_1, ← C_neg, ← C_pow, ← mul_assoc, ← C_mul,
      coeff_C_mul_X_pow, ← C_mul_X_pow_eq_monomial, coeff_C_mul_X_pow]
    by_cases hi : i = n <;> simp [hi]

/-- Choose the i factors contributing X, then the a of those
coming from X^a. The remaining i-a choices carry a minus sign. -/
theorem term_coeff (N a i : ℕ) :
    (term N a).coeff i = (N.choose i : ℤ) * (i.choose a * (-1 : ℤ)^(i-a)) := by
  rw [term, coeff_C_mul, coeff_X_pow_mul']
  split
  · rename_i h
    have e : (1-X : ℤ[X])^(N-a) = ((X + C (1 : ℤ))^(N-a)).comp (-X) := by
      simp [sub_eq_add_neg, add_comm]
    rw [e, neg_coeff, coeff_X_add_C_pow, one_pow, one_mul, ← mul_assoc, ← mul_assoc,
      ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul h]
  · rename_i h
    rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
    simp

theorem shifted_coeff (hK : 0 < K) {d : ℤ} (hd : d = 0 ∨ d = 1) (i : ℕ) :
    ((P K).comp (X + C d)).coeff i =
      (if i = 0 then d else 0) - b K i * bStar d i := by
  rcases hd with rfl | rfl
  · simp [b, bStar]
  · rw [C_1, translate_one hK, coeff_sub, coeff_one, neg_coeff]
    simp [b, bStar]

/-- Multiply (3) at z = 0 by b_n and sum. After reversing the sums,
the coefficient of c i is the coefficient of X^i in P(X + d). -/
theorem transport (K : ℕ) (d : ℤ) (c : ℕ → ℤ) :
    ∑ n ∈ Ico K (r K + 1), b K n * S d c n =
      ∑ i ∈ range (r K + 1), ((P K).comp (X + C d)).coeff i * c i := by
  rw [power_basis K]
  simp only [Polynomial.sum_comp, mul_X_pow_comp, C_comp, finsetSum_coeff,
    coeff_C_mul, coeff_X_add_C_pow, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [S, Finset.mul_sum]
  have hn' := Nat.le_of_lt_succ (mem_Ico.mp hn).2
  refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ hn')) ?_)
  · exact sum_congr rfl fun i _ => by ring
  · intro i _ hi
    have hni : n < i := by simp only [mem_range] at hi; omega
    rw [Nat.choose_eq_zero_of_lt hni, Nat.cast_zero, mul_zero, mul_zero, zero_mul]

theorem at_zero (hK : 0 < K) (d y : ℤ) (c : ℕ → ℤ)
    (hd : d = 0 ∨ d = 1) (hc : c 0 = y) :
    ∑ n ∈ Ico K (r K + 1), b K n * S d c n =
      d * y - ∑ i ∈ Ico K (r K + 1), b K i * bStar d i * c i := by
  rw [transport]
  simp_rw [shifted_coeff hK hd, sub_mul]
  rw [sum_sub_distrib]
  congr 1
  · simp [ite_mul, hc]
  · rw [← sum_range_add_sum_Ico _ (show K ≤ r K + 1 by unfold r; omega)]
    have hz : ∑ i ∈ range K, b K i * bStar d i * c i = 0 :=
      sum_eq_zero fun i hi => by rw [low (mem_range.mp hi), zero_mul, zero_mul]
    rw [hz, zero_add]

end
end UniformDigits.Flat
