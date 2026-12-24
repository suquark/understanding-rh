import Supplement.Recovery.RecoveryRemainder
import Supplement.Recovery.RecoveryRoots

/-! The shift is shared by all four observations. A square bounds
the cost of translation against the exponential gain from the radius. -/
noncomputable section
open scoped ComplexConjugate Topology
open Filter
namespace Disk.Recovery

def shift (n : ℕ) : ℝ := n.sqrt

lemma shift_sq (n : ℕ) : (shift n)^2 ≤ n := by
  unfold shift
  rw [pow_two]
  exact_mod_cast Nat.sqrt_le n

theorem decay {r R M L : ℝ} (hr : 0 < r) (hR : r < R) (hM : 0 ≤ M)
    (hL : 0 < L) (B C : ℝ) (j : ℕ) :
    Tendsto (fun n : ℕ => M*Real.exp (B*shift n)/R^(n+j) /
      (L*Real.exp (C*shift n)/r^n)) atTop (𝓝 0) := by
  let δ := Real.log R - Real.log r
  let D := (B-C)^2 / (2*δ)
  have hd : 0 < δ := sub_pos.mpr (Real.log_lt_log hr hR)
  have hR0 := hr.trans hR
  have e (n : ℕ) : (B-C)*shift n - δ*n ≤ D + (-δ/2)*n := by
    have bound : (B-C)*shift n - δ/2*n ≤ D := by
      apply (le_div_iff₀ (by positivity : 0 < 2*δ)).mpr
      nlinarith only [sq_nonneg (δ*shift n-(B-C)),
        mul_le_mul_of_nonneg_left (shift_sq n) (sq_nonneg δ)]
    linarith only [bound]
  have lt : Tendsto (fun n : ℕ => Real.exp ((-δ/2)*(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (by linarith only [hd] : -δ/2<0))
  have ht := lt.const_mul (M/(L*R^j)*Real.exp D)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => by dsimp; positivity) (fun n => ?_)
  calc
    _ = M/(L*R^j)*Real.exp ((B-C)*shift n - δ*n) := by
      rw [show (B-C)*shift n - δ*n =
          B*shift n - C*shift n - (↑n*Real.log R-↑n*Real.log r) by unfold δ;ring,
        Real.exp_sub,Real.exp_sub,Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,
        Real.exp_log hR0,Real.exp_log hr,pow_add]
      field_simp
    _ ≤ M/(L*R^j)*Real.exp (D + (-δ/2)*n) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (e n)) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

end Disk.Recovery
end
