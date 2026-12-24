import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Nat.Sqrt

/-! A positive contribution at one degree of a fixed-length prefix.
The bound on the required length depends on the pole, not on the phase. -/
noncomputable section
open Real
namespace Disk.Binary

theorem degree_turn {a : ℂ} (hi : 0 < a.im) (ha : 1 < a.re) :
    ∃ N : ℕ, ∀ φ : ℝ, ∃ j : Fin N, √2/2 ≤ cos (φ-(j.val:ℝ)*a.arg) := by
  have pos : 0 < a.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hi.le)
    (fun h => hi.ne (Complex.arg_eq_zero_iff.mp h.symm).2.symm)
  have small : a.arg < π/2 := (le_abs_self _).trans_lt
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl (zero_lt_one.trans ha)))
  obtain ⟨N,big⟩ := exists_nat_gt (2*π/a.arg+1)
  refine ⟨N,fun φ => ?_⟩
  obtain ⟨m,lo,up⟩ := (existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) φ 0).exists
  rw [zsmul_eq_mul] at lo up
  let x := φ-m*(2*π)
  let j := ⌊x/a.arg+1/2⌋₊
  have nonneg : 0 ≤ x/a.arg+1/2 := add_nonneg (div_nonneg lo pos.le) (by norm_num)
  have inrange : j < N := (Nat.floor_lt nonneg).mpr (by
    have h : x/a.arg < 2*π/a.arg :=
      div_lt_div_of_pos_right (by unfold x; linarith only [up]) pos
    linarith)
  have left := mul_le_mul_of_nonneg_right (Nat.floor_le nonneg) pos.le
  have right := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (x/a.arg+1/2)) pos
  rw [add_mul,div_mul_cancel₀ x pos.ne'] at left right
  change (j:ℝ)*a.arg ≤ x+_ at left
  change x+_ < ((j:ℝ)+1)*a.arg at right
  have close : |φ-(j:ℝ)*a.arg-m*(2*π)| ≤ π/4 := by
    unfold x at left right
    exact abs_le.mpr ⟨by linarith only [small,left],by linarith only [small,right]⟩
  refine ⟨⟨j,inrange⟩,?_⟩
  rw [← Real.cos_sub_int_mul_two_pi _ m, ← cos_abs, ← cos_pi_div_four]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) close

end Disk.Binary
