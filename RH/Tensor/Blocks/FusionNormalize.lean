module
public import RH.Tensor.Blocks.FusionWindow

/-!
# Integer transfer after removing the predictable p-powers
No division by p is made in the residue ring. Each column of the
one-block integer matrix is adjusted before any reduction modulo p^h.
-/
@[expose] public section
namespace Fusion.Scaled
open Polynomial FiniteBlocks CyclotomicDigits Finset

variable (p : ℕ) (x z : ℤ)

def level (b i : ℕ) := (b*p+i)/p^2

def adjust (a d : ℕ) (c : ℤ) : ℤ :=
  if a = d then c / p else (p:ℤ)^(d-a-1) * c

noncomputable def step (b j i : ℕ) : ℤ :=
  adjust p (level p b j) (level p (b+1) i) (block p x z j i)

variable [hp : Fact p.Prime]

theorem pay (hc : (p:ℤ) ∣ x^p-z) (b j i : ℕ) (hj : j ≤ i+p) :
    (p:ℤ)^(level p (b+1) i) * block p x z j i =
      (p:ℤ) * p^(level p b j) * step p x z b j i := by
  have le : level p b j ≤ level p (b+1) i := by
    apply Nat.div_le_div_right
    rw [Nat.succ_mul]; omega
  unfold step adjust
  split
  next h =>
    have low : i < j+p*(p-1) := by
      by_contra! hi
      have e : p*(p-1)+p=p^2 := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.one_lt.le, sq]
      have v : level p b j + 1 ≤ level p (b+1) i := by
        unfold level
        rw [← Nat.add_div_right _ (pow_pos hp.out.pos _)]
        apply Nat.div_le_div_right
        rw [Nat.succ_mul]
        omega
      omega
    rw [← h, mul_comm (p:ℤ), mul_assoc, Int.mul_ediv_cancel' (block_cost p x z hc j i low)]
  next h =>
    rw [← mul_assoc, ← pow_succ', ← pow_add,
      show level p b j + 1 + (level p (b+1) i - level p b j - 1) = level p (b+1) i by omega]

noncomputable def state : ℕ → ℕ → ℤ
  | 0, i => if i = 0 then 1 else 0
  | b+1, i => ∑ j ∈ range (i+p+1), step p x z b j i * state b j

theorem balance (hc : (p:ℤ) ∣ x^p-z) (b i : ℕ) :
    (p:ℤ)^(level p b i) * column p (block p x z) b i = (p:ℤ)^b * state p x z b i := by
  induction b generalizing i with
  | zero =>
    by_cases hi : i = 0 <;> simp [state, column, hi, level]
  | succ b ih =>
    rw [column, state, mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, pay p x z hc b j i (Nat.le_of_lt_succ (mem_range.mp hj))]
    calc
      _ = (p:ℤ) * step p x z b j i *
          (p^(level p b j) * column p (block p x z) b j) := by ring
      _ = _ := by rw [ih, pow_succ]; ring

theorem final_level (b i : ℕ) (hi : i < p) : level p b i = b/p := by
  rw [level, sq, ← Nat.div_div_eq_div_mul, add_comm, Nat.add_mul_div_right _ _ hp.out.pos,
    Nat.div_eq_of_lt hi, zero_add]

theorem final_column (hc : (p:ℤ) ∣ x^p-z) (b i : ℕ) (hi : i < p) :
    column p (block p x z) b i = (p:ℤ)^(b-b/p) * state p x z b i := by
  have h := balance p x z hc b i
  rw [final_level p b i hi] at h
  apply mul_left_cancel₀ (pow_ne_zero (b/p) (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:ℤ) ≠ 0))
  rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.div_le_self b p)]

noncomputable def read (n : ℕ) (v : ℕ → ℤ) :=
  ∑ i ∈ range (n%p+1), ((nabla p x z)^[n%p] (X^i)).coeff 0 * v i

noncomputable def quotient (n : ℕ) := read p x z n (state p x z (n/p))

/-- This is the exact quotient after stripping the guaranteed power.
It can still be divisible by p. -/
theorem exact_factor (hc : (p:ℤ) ∣ x^p-z) (n : ℕ) :
    Window.value p x z n = (p:ℤ)^(n/p-n/(p^2)) * quotient p x z n := by
  rw [Window.correct p x z hp.out.pos]
  conv_lhs => lhs; arg 1; arg 2; rw [← Nat.mod_add_div n p]
  rw [Function.iterate_add_apply, read_coeff, zero_add, quotient, read, mul_sum,
    pow_two, ← Nat.div_div_eq_div_mul]
  refine sum_congr rfl fun i hi => ?_
  have hv := Nat.mod_lt n hp.out.pos
  rw [blocks, final_column p x z hc _ i (by have := mem_range.mp hi; omega)]
  ring

end Fusion.Scaled
