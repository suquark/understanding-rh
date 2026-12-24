import RH.Digits.Correction.WeightTransport

/-! Twice the missing power of Γ makes the initial term vanish modulo
twice the denominator. The last split uses gain_delta instead. -/
namespace UniformDigits.Weight.Program
open Finset OnePolynomial BinomialRow
open OneCompute (Input)
variable (v : Params) (w : Input)
local notation "r₀" => r v.m v.h

theorem program_read (i : ℕ) (hi : 1 ≤ i) (lt : i < r₀) :
    2 * den v ∣ p v w i + Y v w i - (q v w i + B v w i) := by
  have prev : B v w i = 2 * (w.x * ∑ k ∈ Ico 1 i,
      (i.choose k:ℤ) * gamma v^(r₀-k) * C v w k) := by
    rw [B,mul_left_comm,mul_sum (s:=Ico 1 i) (a:=2)]
    refine congrArg (w.x * ·) (sum_congr rfl fun k _ => ?_)
    rw [coefficient,ite_eq_right lt.ne,q,rowScale]
    ring
  simp only [p,q,Y,ite_eq_right lt.ne,rowScale,prev]
  refine ⟨w.x*w.y,?_⟩
  rw [←mul_add,add_comm (S _ _ _),←mix_eq,mul_assoc,weighted_row v w i hi lt.le]
  ring

end UniformDigits.Weight.Program
