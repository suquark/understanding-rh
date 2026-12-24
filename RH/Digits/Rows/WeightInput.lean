import RH.Digits.Rows.WeightProgram

/-! A source row may be computed before processing its own choices.
At the last cut all ordinary rows have already been supplied. -/
namespace UniformDigits.Weight.Program
open OneCompute (Input)
open OnePolynomial BinomialRow Finset

theorem input_agree (v : Params) {w u : Input} {n : ℕ}
    (hx : w.x = u.x) (hy : w.y = u.y) (hA : w.A = u.A)
    (hp : ∀ k < n, w.pick k = u.pick k)
    (hn : n < r v.m v.h) :
    input v w (n+1) = input v u (n+1) := by
  have same (i : ℕ) (hi : i < n+1) : S v w i = S v u i := by
    simp only [S,hy]
    split
    · rfl
    · rw [hp (i-1) (by omega)]
  have l : L v w = L v u := by rw [L, L, hx, hA]
  by_cases ht : n+1 = r v.m v.h
  · have hs : S v w = S v u := by
      funext i
      by_cases hi : i < n+1
      · exact same i hi
      · simp [S, show ¬i < r v.m v.h by omega, show i ≠ 0 by omega]
    have hc : C v w = C v u := by
      funext i
      rw [C_eq, C_eq, l, hs]
    rw [input, input, ite_eq_left ht, ite_eq_left ht, gain_eq, gain_eq, hx, hy, hA, hs, hc]
  · have hr : n+1 < r v.m v.h := by omega
    rw [input_eq v w _ hr, input_eq v u _ hr, l]
    exact congrArg Neg.neg (sum_congr rfl fun i hi => by rw [same i (mem_range.mp hi)])

end UniformDigits.Weight.Program
