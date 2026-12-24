import RH.Digits.Arithmetic.Flat
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Multiplicity

/-! In the first range P = X^m. In the second range P is the
flat polynomial of order 2m−1 and gives an exact integer identity. -/

namespace UniformDigits.OnePolynomial

noncomputable section
open Polynomial Finset

def K (m h : ℕ) : ℕ := (2 * h - 1) * (m / h)

def r (m h : ℕ) : ℕ := (4 * h - 3) * (m / h)

def P (m h : ℕ) : ℤ[X] := ∑ a ∈ Ico (K m h) (r m h+1), Flat.term (r m h) a

def b (m h n : ℕ) : ℤ := (P m h).coeff n

/-- The input c n is the constant coefficient of row C_n. -/
def B (m h : ℕ) (d : ℤ) (c : ℕ → ℤ) : ℤ :=
  ∑ n ∈ Ico (K m h) (r m h + 1), b m h n * (Flat.S d c n + Flat.bStar d n * c n)

variable {m h : ℕ}

theorem order_bound (hm : 0 < m) (hh : h ∣ m) : m ≤ K m h - h + 1 := by
  have hp := Nat.pos_of_dvd_of_pos hh hm
  have ht := Nat.div_pos (Nat.le_of_dvd hm hh) hp
  have hl := Nat.le_mul_of_pos_right (h - 1) ht
  rw [K, show 2 * h - 1 = h + (h - 1) by omega, Nat.add_mul, Nat.mul_div_cancel' hh]
  omega

@[simp] theorem K_one (m : ℕ) : K m 1 = m := by simp [K]

@[simp] theorem r_one (m : ℕ) : r m 1 = m := by simp [r]

@[simp] theorem P_one (m : ℕ) : P m 1 = X ^ m := by
  simp [P, Flat.term]

theorem b_formula (m h n : ℕ) (hn : n ≤ r m h) :
    b m h n = ((r m h).choose n : ℤ) *
      ∑ a ∈ Ico (K m h) (n+1), (n.choose a : ℤ) * (-1)^(n-a) := by
  rw [b, P, finsetSum_coeff]
  simp_rw [Flat.term_coeff]
  rw [← Finset.mul_sum]
  refine congrArg (_ * ·) (sum_subset ?_ ?_).symm
  · exact fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le (Nat.succ_le_succ hn)⟩
  · intro i hi h
    rw [Nat.choose_eq_zero_of_lt (show n < i by simp only [mem_Ico] at hi h; omega), Nat.cast_zero, zero_mul]

theorem b_natural (m h n : ℕ) (hn : n ≤ r m h) :
    (b m h n).natAbs ≤ (r m h).choose n * 2^n := by
  rw [b_formula m h n hn, Int.natAbs_mul, Int.natAbs_natCast, ← Nat.sum_range_choose]
  refine Nat.mul_le_mul_left _ ((Int.natAbs_sum_le ..).trans ?_)
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow,
    Int.natAbs_neg, Int.natAbs_one, one_pow, mul_one]
  exact sum_le_sum_of_subset (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)

theorem K_self (hm : 0 < m) : K m m = 2 * m - 1 := by simp [K, Nat.div_self hm]

theorem r_self (hm : 0 < m) : r m m = 4 * m - 3 := by simp [r, Nat.div_self hm]

theorem P_self (hm : 0 < m) : P m m = Flat.P (2 * m - 1) := by
  rw [P, K_self hm, r_self hm, Flat.P, show Flat.r (2*m-1) = 4*m-3 by unfold Flat.r; omega]

theorem B_self (hm : 0 < m) (d u : ℤ) (c : ℕ → ℤ)
    (hd : d = 0 ∨ d = 1) (hc : c 0 = u) : B m m d c = d * u := by
  have hs := Flat.at_zero (show 0 < 2 * m - 1 by omega) d u c hd hc
  rw [eq_sub_iff_add_eq, ← sum_add_distrib, show Flat.r (2 * m - 1) = 4 * m - 3 by
    unfold Flat.r; omega] at hs
  rw [B, K_self hm, r_self hm, ← hs]
  refine sum_congr rfl fun n _ => ?_
  rw [b, P_self hm, Flat.b, mul_add, mul_assoc]

end
end UniformDigits.OnePolynomial
