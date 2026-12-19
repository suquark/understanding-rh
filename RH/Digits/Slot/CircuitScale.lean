module
public import RH.Digits.Recovery.Low.LowPoints

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Digit
open Primes
@[expose] public section

/-- The high case uses the remaining depth N−j and a fixed offset.
The same integer fixes the geometry and all multiplication gates. -/
def scaleN (m N j pad : ℕ) : ℕ :=
  (if 2*j < N then m^5 else N-j+(pad+1))^20

variable {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

theorem scaleN_ok (d : Digit s) :
    (scaleN s.m s.N d.j d.pad.val : ℚ) = d.sizeQ := by
  by_cases h : d.low
  · rw [sizeQ,ite_eq_left h,scaleN,ite_eq_left (show 2*d.j < s.N from h)]
    push_cast
    rfl
  · rw [sizeQ,ite_eq_right h,scaleN,ite_eq_right (show ¬ 2*d.j < s.N from h)]
    push_cast [Nat.cast_sub d.lt.le]
    rfl

theorem scaleN_real (d : Digit s) :
    (scaleN s.m s.N d.j d.pad.val : ℝ) = (d.sizeQ:ℝ) := by
  rw [← scaleN_ok]
  push_cast
  rfl

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Digit
