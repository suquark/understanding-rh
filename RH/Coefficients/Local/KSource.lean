module
public import Mathlib.Data.Real.Basic
@[expose] public noncomputable section
namespace Certified.RationalRead.LocalBound.FiniteDemand

/-- At every positive stage, each prime uses the same bound on t/c.
On a natural stage n it is the integer product n·bound. -/
def sampleBound (n bound : ℕ) := n*bound

lemma covers_scale {c t : ℝ} {bound : ℕ} (ht : 0 < t) (large : c⁻¹ ≤ bound)
    (n : ℕ) (hn : t ≤ n) : (c/t)⁻¹ ≤ (sampleBound n bound:ℝ) := by
  rw [inv_div,div_eq_mul_inv,sampleBound,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left large ht.le).trans
    (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _))

end Certified.RationalRead.LocalBound.FiniteDemand
end
