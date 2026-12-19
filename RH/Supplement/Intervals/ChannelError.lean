module
public import RH.Supplement.Intervals.ChannelBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Divide by the chosen tensor power after combining the two
integer comparisons. Each comparison loses at most one trit. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments.Channel
open Certified.RationalRead.LocalBound.FiniteDemand

open Real

theorem arithmetic {d D a n b m q r y : ℝ} (hd : 0 ≤ d) (upper : d ≤ D)
    (ha : 0 ≤ a) (hn : 0 < n) (hm : 0 ≤ m)
    (rounding : 2*(a+1) ≤ b) (hb : 0 < b)
    (scale : n = (2*D+1)*(m+1))
    (counts : a * log 3 ≤ n * q ∧ n * q ≤ (a+1) * log 3)
    (values : a * r ≤ n * y ∧ n * y ≤ (a+1) * r)
    (mark : |r - d * log 3| ≤ 2*(1/b)) :
    |y - d*q| ≤ 1/(m+1) := by
  have log3 : log 3 ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
  have loss : d * log 3 ≤ 2*D := by
    linarith only [mul_le_mul_of_nonneg_left log3 hd,upper]
  have margin : (2*(a+1))*(1/b) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hb,one_mul]
    exact rounding
  have budget : n * (1/(m+1)) = 2*D+1 := by
    rw [scale,mul_assoc,mul_one_div,div_self (by positivity : m+1 ≠ 0),mul_one]
  rw [abs_le]
  have l := mul_le_mul_of_nonneg_left counts.1 hd
  have u := mul_le_mul_of_nonneg_left counts.2 hd
  have l₃ := mul_le_mul_of_nonneg_left (abs_le.mp mark).1 ha
  have u₃ := mul_le_mul_of_nonneg_left (abs_le.mp mark).2
    (show 0 ≤ a+1 by positivity)
  have small : 0 ≤ 1/b := by positivity
  constructor
  · apply (mul_le_mul_iff_right₀ hn).mp
    linarith only [u,l₃,margin,budget,loss,values.1,small]
  · apply (mul_le_mul_iff_right₀ hn).mp
    linarith only [l,u₃,margin,budget,loss,values.2]

theorem logarithms {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (expo k n:ℝ)*log 3 ≤ n * log k ∧ n * log k ≤ ((expo k n:ℝ)+1)*log 3 := by
  have p : (0:ℝ) < k := by exact_mod_cast hk
  have l : (3:ℝ)^(expo k n) ≤ (k:ℝ)^n := by exact_mod_cast below hk n
  have u : (k:ℝ)^n ≤ (3:ℝ)^(expo k n + 1) := by exact_mod_cast above (k:=k) n
  have left := log_le_log (by positivity) l
  have right := log_le_log (by positivity) u
  rw [log_pow,log_pow] at left right
  rw [Nat.cast_succ] at right
  exact ⟨left,right⟩

def ceiling (e : Line) := ⌈(ExactPrice.RationalOnly.Request.span (sides e) 0).2⌉₊

theorem distance (e : Line) : dist (Survey.site e.1) (Survey.site e.2) ≤ ceiling e := by
  have h := (ExactPrice.RationalOnly.Request.span_spec (sides e) 0).2.1
  have u : (ExactPrice.RationalOnly.Request.span (sides e) 0).2 ≤ (ceiling e:ℚ) := Nat.le_ceil _
  exact h.trans (by exact_mod_cast u)

end ExactPrice.Payments.Channel
end
