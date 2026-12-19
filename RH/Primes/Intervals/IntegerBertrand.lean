import Mathlib.NumberTheory.Bertrand

/-! The elementary part of Mathlib's proof gives the two central binomial
bounds. The comparison of their sizes here uses only natural numbers. -/
namespace IntegerBertrand
open Nat

lemma square (k : ℕ) (hk : 11 ≤ k) : (3*k+4)^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [_root_.pow_succ (2:ℕ)]
    nlinarith [Nat.mul_self_le_mul_self hk]

lemma comparison (n : ℕ) (hn : 578 ≤ n) :
    n * (2*n) ^ sqrt (2*n) * 4 ^ (2*n/3) ≤ 4 ^ n := by
  let r := sqrt (2*n)
  let k := (r-1)/3
  have hr : 34 ≤ r := Nat.le_sqrt'.mpr (by norm_num; omega)
  have h : 2*n ≤ 2^k := calc
    _ ≤ (r+1)^2 := (Nat.sqrt_lt'.mp (lt_add_one r)).le
    _ ≤ (3*k+4)^2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := square k (by omega)
  have budget : 3*k*(r+1) ≤ 2*n := calc
    _ ≤ (r-1)*(r+1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ r^2 := by rw [Nat.sub_mul];exact Nat.sub_le_iff_le_add.mpr (by nlinarith)
    _ ≤ _ := Nat.sqrt_le' _
  have e : k*(r+1)+2*(2*n/3) ≤ 2*n := by rw [mul_assoc] at budget;omega
  calc
    _ ≤ 2^k * (2^k)^r * (2^2)^(2*n/3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h _))
    _ = 2^(k*(r+1)+2*(2*n/3)) := by rw [← _root_.pow_succ',← _root_.pow_mul,← _root_.pow_mul,_root_.pow_add]
    _ ≤ 2^(2*n) := Nat.pow_le_pow_right (by omega) e
    _ = 4^n := pow_mul _ _ _

theorem exists_prime (n : ℕ) (hn : n ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n := by
  rcases le_or_gt 578 n with h|h
  · have lower := four_pow_lt_mul_centralBinom n (by omega)
    contrapose! lower
    have upper := centralBinom_le_of_no_bertrand_prime n (by omega) lower
    exact (Nat.mul_le_mul_left n upper).trans (by rw [← mul_assoc];exact comparison n h)
  have h' : n < 599 := by omega
  revert h'
  refine exists_prime_lt_and_le_two_mul_succ 317 (by norm_num) (by norm_num) ?_
  refine exists_prime_lt_and_le_two_mul_succ 163 (by norm_num) (by norm_num) ?_
  refine exists_prime_lt_and_le_two_mul_succ 83 (by norm_num) (by norm_num) ?_
  refine exists_prime_lt_and_le_two_mul_succ 43 (by norm_num) (by norm_num) ?_
  refine exists_prime_lt_and_le_two_mul_succ 23 (by norm_num) (by norm_num) ?_
  refine exists_prime_lt_and_le_two_mul_succ 13 (by norm_num) (by norm_num) ?_
  refine exists_prime_lt_and_le_two_mul_succ 7 (by norm_num) (by norm_num) ?_
  refine exists_prime_lt_and_le_two_mul_succ 5 (by norm_num) (by norm_num) ?_
  refine exists_prime_lt_and_le_two_mul_succ 3 (by norm_num) (by norm_num) ?_
  refine exists_prime_lt_and_le_two_mul_succ 2 (by norm_num) (by norm_num) ?_
  exact fun small => ⟨2, prime_two, small, by omega⟩

end IntegerBertrand
