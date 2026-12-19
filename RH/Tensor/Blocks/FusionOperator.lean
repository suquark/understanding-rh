module
public import RH.Tensor.Blocks.FusionFrobenius
public import Mathlib.Algebra.Polynomial.Derivative
@[expose] public section

/-! Frobenius step for the Dwork phase over an arbitrary commutative
    ring of characteristic p.  Multiplication by X^b keeps every
    expression polynomial, including the cases i < b. -/

open Polynomial Finset

namespace CyclotomicDigits

variable (p : ℕ) {R : Type*} [CommRing R]

noncomputable def nabla (x z : R) (f : R[X]) : R[X] :=
  derivative f + (C x + C z * X^(p-1)) * f

private noncomputable def D (z : R) : Module.End R R[X] :=
  derivative + LinearMap.mulLeft R (C z * X^(p-1))

private noncomputable def scalar (x : R) : Module.End R R[X] := x • LinearMap.id

private lemma scalar_iterate (x : R) (n : ℕ) (f : R[X]) :
    (scalar x ^ n) f = (x^n) • f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_smul]
    rfl

private lemma euler (n : ℕ) :
    X * derivative (X ^ n : R[X]) = (n : R[X]) * X ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_X_pow, C_eq_natCast, Nat.add_sub_cancel, pow_succ]
    ring

private lemma euler_mul (f g : R[X]) :
    X * derivative (f * g) = X * derivative f * g + f * (X * derivative g) := by
  rw [derivative_mul]
  ring

variable [Fact p.Prime] [CharP R p]

private lemma pure_block (i b : ℕ) (z : R) :
    X^b * (D p z ^ b) (X^i) =
      X^i * ∏ j ∈ range b, ((i:R[X]) - (j:R[X]) + C z * X^p) := by
  induction b with
  | zero => simp
  | succ b ih =>
    let A : R[X] := ∏ j ∈ range b, ((i:R[X]) - (j:R[X]) + C z * X^p)
    let f := (D p z ^ b) (X^i)
    have hA : derivative A = 0 := by
      unfold A
      rw [derivative_prod_finset]
      apply sum_eq_zero
      intro j _
      simp only [map_add, map_sub, derivative_natCast, derivative_mul,
        derivative_C, derivative_X_pow, CharP.cast_eq_zero R p, map_zero,
        zero_mul, mul_zero, sub_zero, add_zero]
    change X^b * f = X^i * A at ih
    have hd := congrArg (fun g : R[X] => X * derivative g) ih
    rw [euler_mul, euler_mul, euler, euler, hA] at hd
    simp only [mul_zero, add_zero] at hd
    have hX : (X : R[X]) * X^(p-1) = X^p := by
      rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
    rw [prod_range_succ, pow_succ' (D p z), Module.End.mul_apply]
    change X^(b+1) * (derivative f + C z * X^(p-1) * f) =
      X^i * (A * ((i:R[X]) - (b:R[X]) + C z * X^p))
    calc
      _ = X^b * (X * derivative f) + (X^b * f) * (C z * X^p) := by
            rw [← hX, pow_succ]
            ring
      _ = _ := by
            rw [eq_sub_iff_add_eq'.mpr hd, mul_assoc (b : R[X]), ih]
            ring

lemma nabla_block (i : ℕ) (x z : R) (h : x ^ p = z) :
    (nabla p x z)^[p] (X ^ i) = (C z)^p * X^(i+p*(p-1)) := by
  have he : nabla p x z = ⇑(D p z + scalar x) := by
    funext f
    change derivative f + (C x + C z * X^(p-1)) * f =
      derivative f + (C z * X^(p-1)) * f + x • f
    rw [smul_eq_C_mul]
    ring
  have hc : Commute (D p z) (scalar x) := by
    change D p z * scalar x = scalar x * D p z
    apply LinearMap.ext
    intro f
    exact map_smul (D p z) x f
  have hs : X^p * (nabla p x z)^[p] (X ^ i) = X^i * ((C z)^p * X^(p^2)) := by
    rw [he, ← Module.End.pow_apply, hc.add_pow, LinearMap.sum_apply, ← blockPolynomial p i x z h,
      mul_sum, mul_sum]
    apply sum_congr rfl
    intro b hb
    have hbp := Nat.le_of_lt_succ (mem_range.mp hb)
    rw [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, Module.End.mul_apply,
      scalar_iterate, map_smul, smul_eq_C_mul, map_pow, nsmul_eq_mul]
    have hX : (X : R[X])^p = X^(p-b) * X^b := by rw [← pow_add, Nat.sub_add_cancel hbp]
    calc
      _ = (p.choose b : R[X]) * (C x * X)^(p-b) * (X^b * (D p z ^ b) (X^i)) := by
            rw [hX, mul_pow]
            ring
      _ = _ := by rw [pure_block]; ring
  apply sub_eq_zero.mp
  apply Polynomial.mul_X_pow_eq_zero (n := p)
  rw [sub_mul, mul_comm _ (X^p), hs, mul_assoc ((C z)^p), ← pow_add,
    show i+p*(p-1)+p = i+p^2 by
      rw [add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Fact.out : p.Prime).pos, sq],
    pow_add]
  ring

end CyclotomicDigits
