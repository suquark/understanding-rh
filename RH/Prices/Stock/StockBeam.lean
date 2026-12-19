module
public import RH.Prices.Stock.StockAverage
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
open Patch Filter
namespace ShortFit.Stock
open Finset
variable {K ι : Type} [Field K] [Fintype ι] {r b : Cube.Batch}
local notation "Trial" => Cube.Checked.HeldCase
variable {c : Trial K ι} {A : ℝ}

/-- Each site contributes at least one to the displacement bound at unit scale. -/
theorem axis_budget (ha : 1 ≤ A) (big : c.cutoff A ≤ (r.n:ℝ)) :
    (Fintype.card ι:ℝ) * tol c.v c.allowance r.h ≤ 1/16 := by
  have hp : 0 ≤ c.factor := by
    have := extent_nonneg c.v
    have := c.allowance_nonneg
    unfold Cube.Checked.HeldCase.factor
    positivity
  let B := Frame.billBound c.v c.sites 1
  have leB : (Fintype.card ι:ℝ) ≤ B := by
    refine le_trans ?_ (Frame.loss_part c.v c.sites 1 zero_le_one)
    rw [← nsmul_one, ← card_univ]
    apply le_trans (le_of_eq (sum_const ..).symm)
    refine Finset.sum_le_sum (fun i _ => ?_)
    unfold Frame.lossBound
    apply Real.le_sqrt_of_sq_le
    have := extent_nonneg c.v
    nlinarith [sq_nonneg (extent c.v)]
  have step : (Fintype.card ι:ℝ) ≤ (B*A)^2 := by
    have sq : (Fintype.card ι:ℝ) ≤ (Fintype.card ι:ℝ)^2 := by
      exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card ι))
    exact sq.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (leB.trans
      (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans leB) ha)) _)
  have t : tol c.v c.allowance r.h = c.factor / r.n := by
    rw [tol, Batch.h, Cube.Checked.HeldCase.factor,div_eq_inv_mul]
  rw [t, ← mul_div_assoc, div_le_iff₀ r.pos_real]
  have high : 16*c.factor*(B*A)^2 ≤ r.n := (max_le_iff.mp (max_le_iff.mp big).2).1
  linarith only [high,mul_le_mul_of_nonneg_right step hp]

end ShortFit.Stock
end
