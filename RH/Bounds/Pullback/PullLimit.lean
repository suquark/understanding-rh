module
public import RH.Bounds.Pullback.PullLine

/-! A list of two rational tests for a bounded image. When m is fixed,
the absolute logarithmic error is at most 1/(m+1). -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

open RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
open Filter Real
namespace Single
variable (s : Grid) (m k : ℕ)

def digits := k*(m+1)
def budget := Request.span (endpoints s) (digits m k)

theorem mark_emits : (Request.mark (endpoints s) k (digits m k)).emit =
    some (.both
      (.le (.mul (budget s m k).1 (.log k)) (.var (line s k).c))
      (.le (.var (line s k).c) (.mul (budget s m k).2 (.log k)))) := rfl

theorem limit (pos : 0 < k) :
    ((budget s m k).2:ℝ)*log k ≤ dist 0 (Survey.site s)*log k + 1/((m:ℝ)+1) := by
  obtain ⟨l,_,e⟩ := Request.span_spec (endpoints s) (digits m k)
  have low : ((budget s m k).1:ℝ) ≤ dist 0 (Survey.site s) := by
    rw [show (0:Plane) = Survey.site 0 by ext; simp [Survey.site]]
    exact l
  have high : ((budget s m k).2:ℝ) - ((budget s m k).1:ℝ) = 1/((digits m k:ℝ)+1) := e
  have nz := log_card_nonneg k
  have small : 1/((digits m k:ℝ)+1)*log k ≤ 1/((m:ℝ)+1) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply (mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos
      (by exact_mod_cast pos : (0:ℝ)<k)).trans (sub_le_self _ one_pos.le)) (by positivity)).trans
    unfold digits
    push_cast
    exact le_add_of_nonneg_right one_pos.le
  linarith only [mul_le_mul_of_nonneg_right low nz,mul_le_mul_of_nonneg_right high.le nz,small]

variable {X A B : Type} [DecidableEq A] (a : Labels X) (u : X → A)

theorem length_pos [Nonempty X] : 0 < (letters a u).length := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact Nat.zero_lt_of_lt (index a u x).isLt

end Single

end ExactPrice.Pullback
end
