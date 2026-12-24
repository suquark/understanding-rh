import RH.Digits.Carries.WholeDigits
import RH.Digits.Parameters.UniformPrice

/-! The charge for one position is proportional to the reciprocal of
its horizontal length. The sum over all positions costs at most one
unit for each output. -/
noncomputable section
namespace UniformDigits.Whole
open Finset BinaryCompute UniformPrice

theorem position_scale (v : Params) (j : Index v) :
    ((atPosition v j).B : ℝ) = UniformPrice.R v.N v.P j := by
  have h : (atPosition v j).B = (v.N - j.val + v.P + 1)^40 := rfl
  rw [h, UniformPrice.R, UniformPrice.u]
  push_cast [Nat.cast_sub (mem_Ico.mp j.property).2.le]
  rfl

private theorem scale {N P j : ℕ} (hj : j ≤ N+P) : 1 ≤ u N P j := by
  have h : (j:ℝ) ≤ N + (P:ℝ) := by exact_mod_cast hj
  unfold u
  linarith only [h]

theorem sum_inverse {N P w k : ℕ} (hw : w ≤ k) (hk : k ≤ N+P) :
    ∑ j ∈ Ico w k, 1 / R N P j ≤ 1 := by
  let f (j : ℕ) := 1 / u N P j
  have step (j : ℕ) (hj : j ∈ Ico w k) : 1 / R N P j ≤ f (j+1) - f j := by
    have h := scale ((mem_Ico.mp hj).2.trans_le hk : j+1 ≤ N+P)
    have he : u N P j = u N P (j+1) + 1 := by unfold u; push_cast; ring
    have hp : 0 < u N P (j+1) := zero_lt_one.trans_le h
    unfold f R
    rw [he]
    calc
      _ ≤ 1 / (u N P (j+1) * (u N P (j+1)+1)) := by
        apply one_div_le_one_div_of_le (by positivity)
        refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ u N P (j+1)+1)
          (by decide : 2 ≤ 40))
        rw [sq]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = _ := by field_simp; ring
  have hf : f k ≤ 1 := div_le_self zero_le_one (scale hk)
  have h0 : 0 ≤ f w := one_div_nonneg.mpr (zero_le_one.trans (scale (hw.trans hk)))
  exact (sum_le_sum step).trans (by rw [sum_Ico_sub f hw]; exact (sub_le_self _ h0).trans hf)

variable {v : Params} {n ε : ℝ}

theorem telescope (hn : 0 ≤ n) (hε : 0 ≤ ε)
    {H bill : Index v → ℝ} {I : ℕ → ℝ} (hI : I v.m = 0)
    (steps : ∀ j : Index v, H j + bill j + n*c/2 ≤
      I (j.val+1) - I j.val + n / R v.N v.P j.val + ε/(2*v.N)) :
    (∑ j, H j) + (∑ j, bill j) + n * (((v.N-v.m:ℕ):ℝ)*c/2 - 1) ≤
      I v.N + ε/2 := by
  have le : v.m ≤ v.N := by have := v.budget; omega
  have hn' : (0:ℝ) < v.N := Nat.cast_pos.mpr (v.m_pos.trans_le le)
  have hstep : (∑ j : Index v, (I (j.val+1) - I j.val)) = I v.N := by
    rw [← Finset.sum_subtype (Ico v.m v.N) (by simp) (fun j => I (j+1) - I j),
      sum_Ico_sub I le, hI, sub_zero]
  have inv : (∑ j : Index v, n / R v.N v.P j.val) ≤ n := by
    rw [← Finset.sum_subtype (Ico v.m v.N) (by simp) (fun j => n / R v.N v.P j)]
    simpa only [mul_sum, mul_one_div, mul_one] using
      mul_le_mul_of_nonneg_left (sum_inverse le (Nat.le_add_right v.N v.P)) hn
  have tol : ((v.N-v.m : ℕ):ℝ) * (ε / (2*v.N)) ≤ ε/2 := by
    calc
      _ ≤ (v.N:ℝ) * (ε / (2*v.N)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
      _ = _ := by field_simp
  have hall := sum_le_sum (s := univ) (fun j _ => steps j)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, hstep] at hall
  simp only [sum_const, card_univ, Index, Fintype.card_coe, Nat.card_Ico, nsmul_eq_mul] at hall
  linarith only [hall, inv, tol]

end UniformDigits.Whole
