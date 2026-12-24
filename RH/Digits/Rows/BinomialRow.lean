import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Ring.Pi

/-! The row of index n translates the monomial of degree n and reads S i
against the coefficient of degree i. At n = 2 this gives S 2 + 2 L S 1 + L² S 0.
The truncation part A h keeps the powers of A with exponents 0 ≤ k < h. -/
namespace UniformDigits.BinomialRow
open Finset

variable {R : Type*} [CommRing R]

def mix (L : R) (S : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range (n+1), (n.choose i : R) * L^(n-i) * S i

def source (L : R) (S : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range n, (n.choose i : R) * L^(n-i) * S i

def part (A : R) (h : ℕ) (S : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range h, (n.choose k : R) * A^k * S (n-k)

theorem mix_eq (L : R) (S : ℕ → R) (n : ℕ) :
    mix L S n = source L S n + S n := by
  simp [mix, source, sum_range_succ]

@[simp] theorem mix_zero (L : R) (S : ℕ → R) : mix L S 0 = S 0 := by
  simp [mix]

@[simp] theorem mix_id (S : ℕ → R) : mix 0 S = S := by
  funext n
  rw [mix_eq, source, sum_eq_zero, zero_add]
  intro i hi
  simp [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hi))]

private theorem choose_chain {n i k : ℕ} (h : k ≤ i) (a b c : R) :
    (n.choose i : R) * a * ((i.choose k : R) * b * c) =
      (n.choose k : R) * b * (((n-k).choose (i-k) : R) * a * c) := by
  simp only [mul_assoc]
  rw [mul_left_comm a, ← mul_assoc, ← Nat.cast_mul, Nat.choose_mul h, Nat.cast_mul]
  ac_rfl

theorem mix_mix (L A : R) (S : ℕ → R) : mix L (mix A S) = mix (L+A) S := by
  funext n
  let f (k j : ℕ) := (n.choose k : R) * (A^j * L^(n-k-j) * ((n-k).choose j : R)) * S k
  simp only [mix, mul_sum]
  trans ∑ i ∈ range (n+1), ∑ k ∈ range (i+1), f k (i-k)
  · refine sum_congr rfl fun i _ => sum_congr rfl fun k hk => ?_
    have h := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [choose_chain h, show n - i = n - k - (i-k) by omega]
    dsimp [f]
    ring
  rw [sum_range_diag_flip]
  refine sum_congr rfl fun k hk => ?_
  rw [show n + 1 - k = n - k + 1 by have := mem_range.mp hk; omega, add_comm L A, add_pow]
  simp only [f, mul_sum, sum_mul]

theorem mix_part (L A : R) (h : ℕ) (S : ℕ → R) : mix L (part A h S) = part A h (mix L S) := by
  funext n
  simp only [mix, part, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k ≤ n
  · rw [show n + 1 = k + (n-k+1) by omega, sum_range_add, sum_eq_zero, zero_add]
    · refine sum_congr rfl fun i _ => ?_
      rw [choose_chain (Nat.le_add_right k i), ← Nat.sub_sub, Nat.add_sub_cancel_left]
    · intro i hi
      simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  · simp only [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero, zero_mul, sum_const_zero]
    refine sum_eq_zero fun i hi => ?_
    simp [Nat.choose_eq_zero_of_lt (show i < k by have := mem_range.mp hi; omega)]

theorem map_mix {R' : Type*} [CommRing R'] (φ : R →+* R') (L : R) (S : ℕ → R) (n : ℕ) :
    φ (mix L S n) = mix (φ L) (fun j => φ (S j)) n := by
  simp only [mix, map_sum, map_mul, map_natCast, map_pow]

theorem eval_mix {I : Type*} (L : I → ℤ) (S : ℕ → I → ℤ) (n : ℕ) (i : I) :
    mix L S n i = mix (L i) (fun j => S j i) n :=
  map_mix (Pi.evalRingHom (fun _ : I => ℤ) i) L S n

end UniformDigits.BinomialRow
