import RH.Analysis.PrimeCounts.WindowTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite check of the midpoint diagram in §5. Both axes use units
of 1/24. Use (1-z/64)^64 ≤ exp(-z) ≤ (1+z/64)^(-64) to decide every
entry of the diagram by integer comparisons. -/
namespace MidpointDiagram
open Real

def columns := [10,6,4,3,3,2,2,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0]
def rows := [13,7,5,3,2,2,1,1,1,1,0,0]

def X (i : Fin 24) : ℕ := 4*i.val+2
def Y (j : Fin 12) : ℕ := 6*j.val+3

def certified (a b : ℕ) (inside : Bool) : Bool :=
  if inside then decide (1536^64 ≤ (1536-a)^64 + (1536-b)^64)
  else decide (1536^64*((1536+a)^64+(1536+b)^64) < (1536+a)^64*(1536+b)^64)

theorem cells : ∀ i : Fin 24, ∀ j : Fin 12,
    (decide (j.val < columns[i.val]?.getD 0) == decide (i.val < rows[j.val]?.getD 0)) &&
    certified (X i) (Y j) (decide (j.val < columns[i.val]?.getD 0)) := by
  decide +kernel

theorem totals : columns.sum = 36 ∧ rows.sum = 36 := by decide

private theorem lower (a : ℕ) (ha : a ≤ 1536) :
    (((1536-a:ℕ) : ℝ) / 1536)^64 ≤ exp (-(a:ℝ)/24) := by
  rw [Nat.cast_sub ha]
  norm_num
  have le : (1536-(a:ℝ))/1536 ≤ exp (-(a:ℝ)/1536) := by
    linarith only [add_one_le_exp (-(a:ℝ)/1536)]
  have pos : 0 ≤ (1536-(a:ℝ))/1536 := by
    have : (a:ℝ) ≤ 1536 := by exact_mod_cast ha
    linarith
  apply (pow_le_pow_left₀ pos le 64).trans
  rw [← exp_nat_mul]
  norm_num
  exact le_of_eq (by ring)

private theorem upper (a : ℕ) :
    exp (-(a:ℝ)/24) ≤ (1536 / ((1536+a:ℕ):ℝ))^64 := by
  rw [neg_div, exp_neg, ← inv_div (↑(1536+a:ℕ) : ℝ) 1536, inv_pow]
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  push_cast
  have le : (1536+(a:ℝ))/1536 ≤ exp ((a:ℝ)/1536) := by
    linarith only [add_one_le_exp ((a:ℝ)/1536)]
  apply (pow_le_pow_left₀ (by positivity) le 64).trans
  rw [← exp_nat_mul]
  norm_num
  exact le_of_eq (by ring)


private theorem exact_test (a b : ℕ) (ha : a ≤ 1536) (hb : b ≤ 1536)
    (s : Bool) (h : certified a b s) :
    1 ≤ exp (-(a:ℝ)/24) + exp (-(b:ℝ)/24) ↔ s = true := by
  cases s with
  | true =>
    have c := of_decide_eq_true
      (show decide (1536^64 ≤ (1536-a)^64 + (1536-b)^64) = true from h)
    simp only [iff_true]
    apply le_trans _ (add_le_add (lower a ha) (lower b hb))
    rw [div_pow, div_pow, ← add_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast c
  | false =>
    have c := of_decide_eq_true
      (show decide (1536^64*((1536+a)^64+(1536+b)^64) < (1536+a)^64*(1536+b)^64) = true from h)
    simp only [Bool.false_eq_true, iff_false, not_le]
    apply lt_of_le_of_lt (add_le_add (upper a) (upper b))
    rw [div_pow, div_pow, div_add_div _ _ (by positivity) (by positivity),
      div_lt_iff₀ (by positivity), one_mul, mul_comm _ (1536^64:ℝ), ← mul_add, add_comm (_ ^ 64) (_ ^ 64)]
    exact_mod_cast c

/-- Either margin of the printed grid tests the same inequality. -/
theorem margins (i : Fin 24) (j : Fin 12) :
    (1 ≤ exp (-(X i:ℝ)/24) + exp (-(Y j:ℝ)/24) ↔ j.val < columns[i.val]?.getD 0) ∧
    (j.val < columns[i.val]?.getD 0 ↔ i.val < rows[j.val]?.getD 0) := by
  obtain ⟨same, rule⟩ := Bool.and_eq_true_iff.mp (cells i j)
  rw [exact_test _ _ (by unfold X; omega) (by unfold Y; omega) _ rule, decide_eq_true_iff]
  exact ⟨Iff.rfl, by simpa using congrArg (· = true) (eq_of_beq same)⟩

end MidpointDiagram
