module
public import RH.Bounds.Pullback.PullNumber
public import RH.Bounds.Stage.StageRoot
public import RH.Certificates.Logarithms.Rounding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The fee of a single bent line is evaluated with rational powers.
This first estimate controls relative error at any distance from zero. -/
@[expose] public section
open Real OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent
namespace ExactPrice.Temperatures

noncomputable def fee (x : ℝ) := -log (1-exp (-x))

theorem fee_gap {x y d : ℝ} (hx : 0 < x) (h : x ≤ y)
    (hd : 0 ≤ d) (hg : y-x ≤ d*x) :
    |fee x - fee y| ≤ d := by
  have p : 0 < 1-exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have u : 1-exp (-x) ≤ 1-exp (-y) :=
    sub_le_sub_left (exp_le_exp.mpr (neg_le_neg h)) _
  have e : 0 < 1-exp (-y) := p.trans_le u
  have hi : exp (-x) - exp (-y) ≤ (y-x)*exp (-x) := by
    have k := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos (-x)).le
    rw [←exp_add,show x-y + -x = -y by ring] at k
    linarith only [k]
  have lo : x * exp (-x) ≤ 1-exp (-x) := by
    have k := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
    rw [←exp_add,add_neg_cancel,exp_zero] at k
    linarith only [k]
  have cut := hi.trans ((mul_le_mul_of_nonneg_right hg (exp_pos (-x)).le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left lo hd : d*x*exp (-x) ≤ d*(1-exp (-x))))
  rw [fee,fee,neg_sub_neg,abs_of_nonneg (sub_nonneg.mpr (log_le_log p u)),←log_div e.ne' p.ne']
  apply (log_le_sub_one_of_pos (div_pos e p)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ p]
  linarith only [cut]

def fine (k : ℕ) : ℕ := 8*(k+1)

theorem fine_le (k : ℕ) :
    3 / (fine k:ℝ) ≤ (Grid.rounding k).val := by
  have h : (1:ℝ)/2 ≤ log 2 := by
    have e := one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at e
    exact e
  rw [Grid.rounding,Amount.val_scale,Amount.val_nat,fine]
  push_cast
  have t : 0 < (k:ℝ)+1 := by positivity
  field_simp
  linarith only [h]

/-- Denominator of the rational power. -/
def repeats (q : ℚ) (k : ℕ) := ⌈(fine k:ℚ)*q⌉₊ + 1

noncomputable def point (q : ℚ) (k : ℕ) :=
  (repeats q k:ℝ) * log (1 + (q:ℝ)/repeats q k)

theorem point_bounds {q : ℚ} (pos : 0 < q) (k : ℕ) :
    0 < point q k ∧ point q k ≤ q ∧
    (q:ℝ) ≤ point q k * (1+1/(fine k:ℝ)) := by
  let n : ℝ := repeats q k
  let a : ℝ := fine k
  have nn : 0 < n := Nat.cast_pos.mpr (Nat.succ_pos _)
  have an : 0 < a := Nat.cast_pos.mpr (Nat.mul_pos (by decide) (Nat.succ_pos _))
  have qp : 0 < (q:ℝ) := by exact_mod_cast pos
  have le : a * (q:ℝ) ≤ n := by
    have z : (fine k:ℚ)*q ≤ (repeats q k:ℚ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    simpa [a,n] using (Rat.cast_le (K:=ℝ)).mpr z
  let u : ℝ := 1+(q:ℝ)/n
  have big : 1 < u := lt_add_of_pos_right _ (div_pos qp nn)
  have up : 0 < u := zero_lt_one.trans big
  have live := mul_pos nn (log_pos big)
  refine ⟨live,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos up) nn.le).trans_eq ?_
    dsimp [u]
    field_simp
    ring
  · have h : u ≤ 1+1/a := by
      apply add_le_add_right
      rw [div_le_div_iff₀ nn an,one_mul,mul_comm]
      exact le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h live.le)
    have r := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos up) nn.le) up.le
    refine le_trans (le_of_eq ?_) r
    rw [mul_assoc,sub_mul,inv_mul_cancel₀ up.ne',one_mul]
    dsimp [u]
    field_simp
    ring

end ExactPrice.Temperatures
end
