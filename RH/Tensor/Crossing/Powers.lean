module

public import RH.Tensor.Crossing.Form
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal

public import Mathlib.Data.Nat.Choose.Basic

/-! The prefix of order B is one coefficient after multiplication by
(1-X)⁻¹. Pascal's rule cancels an additional factor (1-X) at each step. -/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Finset Polynomial

def prefixEntry (n j : ℕ) : ℤ := (n+j).choose j

theorem prefix_coeff (B n : ℕ) (p : Polynomial ℤ) :
    (∑ i ∈ range (B+1), prefixEntry (n+1) (B-i) * ((1-X)*p).coeff i) =
    ∑ i ∈ range (B+1), prefixEntry n (B-i) * p.coeff i := by
  simp only [sub_mul,one_mul,coeff_sub,mul_sub,sum_sub_distrib]
  rw [sum_range_succ _ B,sum_range_succ' _ B,coeff_X_mul_zero,mul_zero,add_zero,
    add_sub_right_comm,← sum_sub_distrib,sum_range_succ _ B]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) ?_
  · have e : B-i = B-(i+1)+1 := by have := mem_range.mp hi; omega
    rw [coeff_X_mul,← sub_mul,e]
    simp only [prefixEntry]
    rw [← Nat.add_assoc (n+1) _ 1,Nat.choose_succ_succ',Nat.cast_add,
      add_sub_cancel_left,Nat.add_right_comm n 1,Nat.add_assoc]
  · simp [prefixEntry]

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end

/-! For a bounded linear combination of coefficients, one index suffices
to separate two polynomial factors. -/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Polynomial Finset

theorem convolve (M w : ℕ) (U V : Polynomial ℤ) (h : Fin (M+1) → ℤ) :
    (∑ i : Fin (M+1), h i * (X^w * (U*V)).coeff i.val) =
      ∑ j : Fin (M+1), U.coeff j.val *
        (∑ i : Fin (M+1), h i * (X^(w+j.val) * V).coeff i.val) := by
  have expand (i : Fin (M+1)) :
      (X^w * (U*V)).coeff i.val =
        ∑ j : Fin (M+1), U.coeff j.val * (X^(w+j.val) * V).coeff i.val := by
    rw [mul_left_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Fin.sum_univ_eq_sum_range (fun j => U.coeff j * ((X : Polynomial ℤ)^(w+j) * V).coeff i.val)]
    have sh (j : ℕ) : X^(w+j) * V = X^j * (X^w * V) := by
      rw [Nat.add_comm, pow_add, mul_assoc]
    simp_rw [sh,coeff_X_pow_mul']
    refine Eq.trans ?_ (sum_subset (range_mono i.isLt) ?_)
    · refine sum_congr rfl fun j hj => ?_
      simp only [Nat.le_of_lt_succ (mem_range.mp hj), ↓reduceIte]
    · intro j _ hj
      simp [show ¬ _ ≤ _ from fun he => hj (mem_range.mpr (Nat.lt_succ_of_le he))]
  simp_rw [expand,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions.Crossing
open Finset Polynomial

theorem low_sum (B n : ℕ) (f : ZP) :
    (∑ k : Fin (B+1), f.coeff k.val) =
    ∑ i : Fin (B+1), prefixEntry n (B-i.val) * (((1-X)^n * f).coeff i.val) := by
  induction n with
  | zero => simp [prefixEntry]
  | succ n ih =>
    rw [ih,pow_succ',mul_assoc]
    simpa only [← Fin.sum_univ_eq_sum_range] using (prefix_coeff B n ((1-X)^n*f)).symm

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions.Crossing
end
