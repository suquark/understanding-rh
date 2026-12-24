import Mathlib.Data.ZMod.Basic
import RH.Digits.Parameters.WeightParams

/-! The weighted row calculation. The end cut is physically the last
row. Its first piece is never read by the inverse transform. -/
namespace UniformDigits.Weight
open Finset BinomialRow OnePolynomial

namespace Program
open OneCompute (Input Fan)
variable (v : Params) (w : Input)

theorem S_zero : S v w 0 = w.y := by simp [S]

theorem S_end : S v w (r v.m v.h) = 0 := by
  simp [S, (v.m_pos.trans_le v.row_bounds.1).ne']

theorem prior_eq (n : ℕ) : prior v w n = source (-(L v w)) (S v w) n := by
  simp only [prior,source,OneCompute.choose_eq]

theorem C_eq (n : ℕ) : C v w n = mix (-(L v w)) (S v w) n := by
  rw [C,prior_eq,mix_eq]

theorem gain_eq : gain v w = core v.m v.h (gamma v) w.x w.A (S v w) (C v w) := by
  unfold gain core
  refine sum_congr rfl fun n hn => ?_
  rw [OneCompute.weights_eq _ _ _ (Nat.le_of_lt_succ (mem_Ico.mp hn).2), Int.cast_id]
  simp only [subtotal,part,OneCompute.choose_eq]

theorem input_eq (n : ℕ) (hr : n < r v.m v.h) :
    input v w n = -source (-(L v w)) (S v w) n := by
  rw [input, ite_eq_right hr.ne, prior_eq]

theorem split_eq (n : ℕ) (hn : 0<n) (hr : n<r v.m v.h) :
    split v w n = (S v w n, -C v w n) := by
  have hs : S v w n = (w.pick (n-1) : ℤ) := by
    simp [S, hn.ne', hr]
  rw [split, OneCompute.cut, input, ite_eq_right hr.ne, C, hs]
  exact Prod.ext rfl (by simp only; ring)

theorem leaves (t : Fan) (a : ℕ) : ∑ k, leaf v w t a k = value v w a := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  let s := OneCompute.picks t a
  change ((s.left : ℤ) - s.root) + (value v w a - s.left + s.root) = value v w a
  ring

end Program
end UniformDigits.Weight
