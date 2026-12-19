module
public import RH.Tensor.Blocks.FusionIntegral
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
@[expose] public section

open Polynomial CyclotomicDigits
namespace FiniteBlocks
variable (p : ℕ) [Fact p.Prime]

/-- After clearing the positive denominator p^2(p-1), the exponent obtained
from the matrix, plus n/(p-1) minus v_p(n!), is at least n(p-1)/p^2. -/
lemma slope (n : ℕ) :
    (p-1)^2*n + p^2*((p-1)*padicValNat p n.factorial) ≤
    p^2*(n+(p-1)*(n/p-n/(p^2))) := by
  have prime : p.Prime := Fact.out
  have e : p-1+1=p := by have := prime.one_lt; omega
  have f : (p-1)*padicValNat p n.factorial ≤ p*(n/p) := by
    rw [← padicValNat_mul_div_factorial (p:=p) n]
    by_cases h : p*(n/p) = 0
    · rw [h]; simp
    · exact (sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p:=p) h).le
  have g : (p-1)*(n/p) ≤ p*(n/p - n/(p^2)) := by
    rw [pow_two, ← Nat.div_div_eq_div_mul, Nat.mul_sub]
    have he : (p-1)*(n/p)+n/p = p*(n/p) := by
      rw [← Nat.succ_mul]; exact congrArg (· * (n/p)) e
    have := Nat.mul_div_le (n/p) p
    omega
  have l := Nat.mul_div_le n p
  have l' := Nat.mul_le_mul_right (n-p*(n/p)) (Nat.pow_le_pow_left (Nat.sub_le p 1) 2)
  have h := Nat.sub_add_cancel l
  have h' := Nat.mul_le_mul_left (p*(p-1)) g
  nlinarith only [Nat.mul_le_mul_left (p^2) f, h', l', congrArg ((p-1)^2 * ·) h,
    congrArg (p^2 * ·) h, congrArg (fun y ↦ p^2*(n/p)*y) e]

end FiniteBlocks
