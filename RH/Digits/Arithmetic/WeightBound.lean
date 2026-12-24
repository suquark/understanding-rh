import RH.Digits.Arithmetic.WeightBoundRows
import RH.Digits.Correction.WeightTransport
import RH.Digits.Arithmetic.WeightParamsOutput

/-!
All heights are uniform in the assigned bits and choices. The input to the
last row is bounded by the same binomial operation as the preceding rows.
The two terminal cuts share this input and the same bound.
-/

namespace UniformDigits.Weight.Budget
open Finset OnePolynomial Program
variable (v : OneParameters.Input) (w : OneCompute.Input) {n : ℕ}
local notation "rows" => r v.m v.h

/-- A previous second piece is subject to the original cut, whose
threefold allowance fits into the bound for a monomial of that degree. -/
private theorem second_bound (hq : w.A < v.Q) (hp : Picks v w)
    (hn : 0 < n) (hr : n < rows) :
    (C v w n).natAbs ≤ (G v * D v)^n := by
  have legal : OneCompute.Legal (input v w n) (w.pick (n-1)) (T v n) (F v) := by
    refine ⟨T_pos v n, F_pos v, ?_, hp n hn hr.le⟩
    rw [input_eq v w _ hr, Int.natAbs_neg, T, ite_eq_right hr.ne]
    exact source_bound v w hq hp hn hr.le
  have h := (OneCompute.cut_legal legal).2.2.2
  change (split v w n).2.natAbs ≤ _ at h
  rw [split_eq v w _ hn hr, T, ite_eq_right hr.ne, mul_right_comm] at h
  have room : 3 * F v ≤ B v := by
    rw [B, pow_succ']
    exact Nat.mul_le_mul_right _ (le_trans (by decide) (BinaryBound.floor_row v))
  rw [← row_exact v hn]
  simpa only [Int.natAbs_neg] using h.trans (Nat.mul_le_mul_right _ room)

private def allowance (n : ℕ) := Nat.choose rows n * 2^n * spread v ^ rows

private theorem term_bound {a z : ℤ} (hn : n ≤ rows)
    (ha : a.natAbs ≤ Nat.choose rows n * 2^n)
    (hz : G v ^ (v.h-1) * z.natAbs ≤ spread v ^ n) :
    G v ^ (v.h-1) * (a * gamma v^(rows-n) * z).natAbs ≤ allowance v n := by
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, gamma_abs]
  have g : G v ≤ spread v := Nat.le_mul_of_pos_right _ (Nat.add_pos_left (D_pos v) _)
  calc
    _ = a.natAbs * (G v^(rows-n) * (G v^(v.h-1) * z.natAbs)) := by ring
    _ ≤ _ := Nat.mul_le_mul ha
      ((Nat.mul_le_mul (Nat.pow_le_pow_left g (rows-n)) hz).trans_eq (pow_sub_mul_pow _ hn))

private theorem low_bound (hq : w.A < v.Q) (hp : Picks v w) :
    G v ^ (v.h-1) * (Program.B v w rows).natAbs ≤ ∑ i ∈ range (K v.m v.h), allowance v i := by
  rw [Program.B, Int.natAbs_mul]
  refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (bit_x w)).trans_eq (one_mul _))).trans ?_
  by_cases hh : v.h = 1
  · have eq : K v.m v.h = rows := by simp [hh]
    rw [eq]
    refine (Nat.mul_le_mul_left _ (Int.natAbs_sum_le ..)).trans ?_
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset
      (show Ico 1 rows ⊆ range rows from fun i hi => mem_range.mpr (mem_Ico.mp hi).2))
    intro i hi
    obtain ⟨hn,hr⟩ := mem_Ico.mp hi
    rw [low_end v w hi, ite_eq_left hh]
    apply term_bound v hr.le
    · rw [Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    rw [hh,Nat.sub_self,pow_zero,one_mul]
    exact (second_bound v w hq hp hn hr).trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _)
  simp [coefficient, hh]

/-- Low and high degrees use disjoint parts of the same binomial sum.
The scale Γ^(h-1) equals one when the low terms are present. -/
theorem terminal_bound (hq : w.A < v.Q) (hp : Picks v w) :
    (gain v w - den v * w.x * w.y).natAbs ≤ T v rows := by
  have eq : gain v w - den v*w.x*w.y =
      Program.B v w rows - finalDelta v.m v.h (gamma v) w.A (S v w) := by
    linarith only [gain_delta v w]
  have high : G v ^ (v.h-1) * (finalDelta v.m v.h (gamma v) w.A (S v w)).natAbs ≤
      ∑ i ∈ Ico (K v.m v.h) (rows+1), allowance v i := by
    refine (Nat.mul_le_mul_left _ (Int.natAbs_sum_le ..)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hr := Nat.le_of_lt_succ (mem_Ico.mp hi).2
    exact term_bound v hr (b_natural _ _ _ hr) (delta_bound v w hq hp i)
  have hkr : K v.m v.h ≤ rows + 1 := by
    unfold K r
    exact le_trans (Nat.mul_le_mul_right _ (by have := v.h_pos; omega)) (Nat.le_succ _)
  have hd : v.h-1 ≤ rows := (Nat.sub_le ..).trans (v.h_le_m.trans v.row_bounds.1)
  rw [eq, terminal]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (G_pos v) (v.h-1))
  refine (Nat.mul_le_mul_left _ (Int.natAbs_sub_le ..)).trans ?_
  rw [mul_add]
  refine (Nat.add_le_add (low_bound v w hq hp) high).trans ?_
  rw [sum_range_add_sum_Ico _ hkr]
  have bin : (∑ i ∈ range (rows+1), Nat.choose rows i * 2^i) = 3^rows := by
    simpa [mul_comm] using (add_pow (2:ℕ) 1 rows).symm
  unfold allowance
  rw [← sum_mul, bin, ← mul_pow, mul_left_comm (G v ^ (v.h-1)), ← pow_add, Nat.add_sub_of_le hd,
    ← mul_pow]
  exact Nat.pow_le_pow_left (spread_room v) _

theorem program_legal (hq : w.A < v.Q) (hp : Picks v w)
    (hn : 0 < n) (hr : n ≤ rows) :
    OneCompute.Legal (input v w n) (w.pick (n-1)) (T v n) (F v) := by
  refine ⟨T_pos v n, F_pos v, ?_, hp n hn hr⟩
  rcases hr.eq_or_lt with e|lt
  · subst n
    rw [input, ite_eq_left rfl]
    exact terminal_bound v w hq hp
  rw [input_eq v w n lt, Int.natAbs_neg, T, ite_eq_right lt.ne]
  exact source_bound v w hq hp hn lt.le

theorem input_height (hq : w.A < v.Q) (hp : Picks v w)
    (hn : 0 < n) (hr : n ≤ rows) :
    (input v w n).natAbs ≤ T v n :=
  (program_legal v w hq hp hn hr).2.2.1

theorem value_bound (hq : w.A < v.Q) (hp : Picks v w) (a : ℕ) :
    (value v w a).natAbs ≤ Tfinal v a := by
  by_cases ha : a = 0
  · rw [value, ite_eq_left ha, Tfinal, ite_eq_left ha, Int.natAbs_mul]
    simpa only [mul_one] using Nat.mul_le_mul (bit_x w) (bit_y w)
  rw [value, ite_eq_right ha, Tfinal, ite_eq_right ha]
  exact terminal_bound v w hq hp

end UniformDigits.Weight.Budget
