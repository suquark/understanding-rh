module

public import RH.Tensor.Blocks.FusionIntegral
public import Mathlib.Data.Nat.Factorial.Basic

/-! Executable integer computation of the coefficient in the splitting function.
At time n, the list starts with C_n and runs backwards for at most p cells.
An entry beyond time 0 is never read. -/
@[expose] public section
namespace Fusion.Window
open Polynomial CyclotomicDigits

variable {R : Type*} [CommRing R] (p : ℕ) (x z : R)

def window : ℕ → List R
  | 0 => [1]
  | n + 1 =>
    let w := window n
    let t := if p-1 ≤ n then z * n.descFactorial (p-1) * w[p-1]?.getD 0 else 0
    (x * w[0]?.getD 0 + t) :: w.take (p-1)

def value (n : ℕ) := (window p x z n)[0]?.getD 0

private lemma shift (n : ℕ) (f : R[X]) :
    (nabla p x z)^[n+1] (X*f) =
    X * (nabla p x z)^[n+1] f + C ((n:R)+1) * (nabla p x z)^[n] f := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply, Function.iterate_one, nabla, derivative_mul,
      derivative_X, Nat.cast_zero, zero_add, map_one]
    ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' _ (n+1)]
    simp only [nabla, map_add, derivative_mul, derivative_X, derivative_C, derivative_one,
      Nat.cast_succ, map_one]
    rw [Function.iterate_succ_apply' _ n]
    unfold nabla
    ring

/-- Exactly j differentiations must hit the distinguished monomial. -/
theorem monomial (n j : ℕ) :
    ((nabla p x z)^[n] (X^j)).coeff 0 =
      (n.descFactorial j:R) * ((nabla p x z)^[n-j] 1).coeff 0 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp [coeff_X_pow]
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [pow_succ', shift, coeff_add, coeff_X_mul_zero, zero_add,
        coeff_C_mul, ih, Nat.succ_descFactorial_succ, Nat.succ_sub_succ_eq_sub,
        Nat.cast_mul, Nat.cast_succ, mul_assoc]

private lemma linear (n : ℕ) (f g : R[X]) :
    (nabla p x z)^[n] (C x * f + C z * g) =
    C x * (nabla p x z)^[n] f + C z * (nabla p x z)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, nabla, map_add, derivative_mul, derivative_C]
    ring

theorem next (n : ℕ) :
    ((nabla p x z)^[n+1] 1).coeff 0 =
    x * ((nabla p x z)^[n] 1).coeff 0 +
      z * n.descFactorial (p-1) * ((nabla p x z)^[n-(p-1)] 1).coeff 0 := by
  have h : nabla p x z 1 = C x * 1 + C z * X^(p-1) := by simp [nabla]
  rw [Function.iterate_succ_apply, h, linear, coeff_add, coeff_C_mul, coeff_C_mul,
    monomial, mul_assoc]

theorem lookup (hp : 0 < p) (n i : ℕ) (hi : i < p) (hn : i ≤ n) :
    (window p x z n)[i]?.getD 0 = ((nabla p x z)^[n-i] 1).coeff 0 := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [window]
  | succ n ih =>
    cases i with
    | zero =>
      simp only [window, List.getElem?_cons_zero, Option.getD_some, Nat.sub_zero, next]
      rw [ih 0 hp (Nat.zero_le _), Nat.sub_zero]
      split
      · rw [ih (p-1) (by omega) (by omega)]
      · simp [Nat.descFactorial_of_lt (show n < p-1 by omega)]
    | succ i =>
      rw [window, List.getElem?_cons_succ, List.getElem?_take_of_lt (by omega),
        ih i (by omega) (by omega), Nat.succ_sub_succ_eq_sub]

theorem correct (hp : 0 < p) (n : ℕ) :
    value p x z n = ((nabla p x z)^[n] 1).coeff 0 :=
  lookup p x z hp n 0 hp (Nat.zero_le _)

/-- The same finite computation works over a finite quotient ring. -/
theorem map_value {A : Type*} [CommRing A] (φ : R →+* A) (hp : 0 < p) (n : ℕ) :
    φ (value p x z n) = value p (φ x) (φ z) n := by
  rw [correct p x z hp, correct p _ _ hp, ← coeff_map, FiniteBlocks.with_map,
    Polynomial.map_one]

end Fusion.Window
