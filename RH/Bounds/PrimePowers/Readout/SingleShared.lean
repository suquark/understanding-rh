import RH.Bounds.PrimePowers.Readout.SinglePlan
import RH.Bounds.PrimePowers.Readout.BinaryShared
import RH.Bounds.PrimePowers.Low.BinarySensorDepthScale

/-! One row per original interval and lane. The common shift is charged
per signal. Only the exponential error uses the total number of rows. -/
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes NumberField
open Certified Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace UniformDigits.Whole.End.Single
open BinaryCompute Real BinarySensorDepth
open BinaryAngles (Idx)

variable (v : Params) (n : ℕ) {outer core : Band} (reg : RegularL v.b v.m v.q outer core)

/-- The sum counts every input interval exactly once. A joined sequence of
dilates still uses a single row. -/
theorem interval_count :
    Fintype.card (masks v n reg).I = ∑ i : Idx v n, (plan v n reg i).B.card := by
  change Fintype.card (Σ i, (plan v n reg i).Key) = _
  simp only [Fintype.card_sigma,BinomialRead.Intervals.Key,Fintype.card_coe,Band.card]

theorem row_count (hc : outer.card ≤ v.m^3) :
    Fintype.card (masks v n reg).I ≤ n * v.m^5 := by
  have per : outer.card + 1 ≤ 2 * v.m^3 := by
    have one : 1 ≤ v.m^3 := Nat.pow_pos v.m_pos
    omega
  have size : 2 * v.b^2 ≤ v.m := by
    refine (Nat.mul_le_mul_right _ (v.q_two.trans v.q_le_b)).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right v.b_pos (le_trans (by decide) v.large)
  rw [interval_count]
  calc
    _ ≤ ∑ _ : Idx v n, 2 * v.m^3 := Finset.sum_le_sum fun i _ =>
      (card v n reg i).trans per
    _ = Fintype.card (Idx v n) * (2*v.m^3) := by simp
    _ ≤ v.m*v.b^2*n*(2*v.m^3) := Nat.mul_le_mul_right _ (BinaryAngles.signal_count v n)
    _ = n * v.m^4 * (2*v.b^2) := by ring
    _ ≤ n * v.m^4 * v.m := Nat.mul_le_mul_left _ size
    _ = _ := by rw [mul_assoc,← pow_succ]

private theorem entropy :
    4 * ((n:ℝ)*v.m^5 * (exp (-(3*(v.b:ℝ))) / (BinaryAngles.cutoff v / 2))) ≤ n := by
  have hb := base_lower v
  have hm : 32 ≤ (v.m:ℝ) := hb.trans (by exact_mod_cast v.b_le_m)
  have hp : 0 < (v.m:ℝ) := by linarith only [hm]
  have small : 32 * (v.b:ℝ)^3 ≤ v.m := by
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    rw [← pow_succ']
    exact_mod_cast (show v.b^4 ≤ v.m from Nat.pow_le_pow_right v.b_pos
      (by have := v.large; omega))
  rw [BinaryAngles.cutoff, exp_neg]
  calc
    _ = (n:ℝ) * (8 * (v.m:ℝ)^6 * (32 * (v.b:ℝ)^3) / exp (3*v.b)) := by
      rw [div_div_eq_mul_div, div_inv_eq_mul]
      ring
    _ ≤ n := by
      refine mul_le_of_le_one_right (Nat.cast_nonneg n) ((div_le_one (exp_pos _)).mpr ?_)
      refine le_trans ?_ (log_room v)
      calc
        _ ≤ (v.m:ℝ) * v.m^6 * v.m := by gcongr; linarith only [hm]
        _ = (v.m:ℝ)^8 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith only [hm]) (by decide)

/-- One fee per original integer, regardless of its number of layers. -/
private theorem signal_fee :
    (Fintype.card (Idx v n) : ℝ) * (((v.b:ℝ)+3*v.b) / (BinaryAngles.cutoff v / 2)) + n
      ≤ n*((v.m:ℝ)^2*(v.b:ℝ)^60) := by
  have hb := base_lower v
  have hm : 1 ≤ (v.m:ℝ) := by exact_mod_cast v.m_pos
  have hb' : 1 ≤ (v.b:ℝ) := by linarith
  have hc : (Fintype.card (Idx v n):ℝ) ≤ (v.m:ℝ)*v.b^2*n :=
    by exact_mod_cast BinaryAngles.signal_count v n
  rw [BinaryAngles.cutoff, div_div_eq_mul_div, div_inv_eq_mul]
  calc
    _ ≤ (v.m:ℝ)*v.b^2*n*(((v.b:ℝ)+3*v.b)*2*(32*v.m*(v.b:ℝ)^3)) + n := by gcongr
    _ = (n:ℝ) * (256*(v.m:ℝ)^2*v.b^6 + 1) := by ring
    _ ≤ n * ((v.m:ℝ)^2 * (v.b:ℝ)^6 * 257) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      linarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) hm)
        (one_le_pow₀ (n:=6) hb')]
    _ ≤ n * ((v.m:ℝ)^2 * (v.b:ℝ)^6 * (v.b:ℝ)^54) := by
      gcongr
      exact (show (257:ℝ) ≤ 32^54 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hb _)
    _ = _ := by rw [mul_assoc ((v.m:ℝ)^2), ← pow_add]

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)

theorem shared (hc : outer.card ≤ v.m^3) :
    Shared Z i (table v n) (masks v n reg) (n*((v.m:ℝ)^2*(v.b:ℝ)^60)) := by
  refine BinomialRead.shared Z i (table v n) (plan v n reg) (End.x v n)
    (Nat.cast_nonneg v.b) (BinaryAngles.cutoff_pos v) (width v n) (left v n reg) ?_
  refine le_trans (add_le_add le_rfl ?_) (signal_fee v n)
  have pos := BinaryAngles.cutoff_pos v
  refine le_trans ?_ (entropy v n)
  have rows : (Fintype.card (masks v n reg).I:ℝ) ≤ (n:ℝ)*v.m^5 :=
    by exact_mod_cast row_count v n reg hc
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rows (by positivity)) (by norm_num)

end UniformDigits.Whole.End.Single
end
