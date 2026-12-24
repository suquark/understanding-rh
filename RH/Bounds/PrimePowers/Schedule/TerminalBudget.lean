-- Modified for the v2 source cleanup. See NOTICE.
import RH.Bounds.PrimePowers.Schedule.BinaryUpperFees
import RH.Bounds.PrimePowers.Sensors.RampTicketShape

/-! The first shift clears the long rows. It is below the bound b/X
used for the short rows. Only this ordering of the shifts is needed. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField Real Finset
open Certified.RationalRead.LocalBound.FiniteDemand
open Activation Thermal.Witness Primes
open Disk.Binary Disk.Binary.Sensor
open RampBand (seed seed_pos)
open scoped Classical
namespace RampSingleBand

variable {J t H : ℕ} {outer core B : Band}

theorem terminal_ratio (hj : 100000 ≤ J) (hH : 20*J*t ≤ H) :
    seed H / 2 < (b t:ℝ) / X J t := by
  let k := (2*J+99)*t
  have ex : (X J t:ℝ) = (b t:ℝ) * 2^k := by
    simp only [X,m,b,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,←pow_add]
    congr 1
    unfold k
    ring
  have ek : k ≤ H := (Nat.mul_le_mul_right _ (show 2*J+99 ≤ 20*J by omega)).trans hH
  have hb : (0:ℝ) < b t := by exact_mod_cast b_pos t
  have le : 1/(2:ℝ)^H ≤ 1/(2:ℝ)^k :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ek)
  rw [ex,seed,σ,Nat.mul_one,show (b t:ℝ)/((b t:ℝ)*2^k) = 1/2^k by field_simp]
  exact (half_lt_self (by positivity)).trans_le le

theorem terminal_space (hj : 100000 ≤ J) (hb : 32 ≤ b t) :
    8 * log (m J t) + exp (-(8 * log (m J t))) + 16 ≤ 16 * log (m J t) + 1 := by
  have big : 2^5 ≤ (m J t:ℝ) := by
    exact_mod_cast hb.trans (Nat.le_self_pow (show J ≠ 0 by omega) _)
  have two : 1/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have low := log_le_log (by norm_num : (0:ℝ)<2^5) big
  rw [log_pow] at low
  norm_num at low
  have spare := exp_le_one_iff.mpr (by linarith only [low,two] : -(8 * log (m J t)) ≤ 0)
  linarith only [low,two,spare]

variable {L : Type} {n : ℕ} {ρ : ℝ}

theorem terminal_reserve (initial : Initial J t outer core B) (hj : 100000 ≤ J)
    (hH : 20*J*t ≤ H)
    (y : Fin n → L → 𝓞 ℚ) (hr : 0 < ρ) :
    ((b t:ℝ)/X J t + seed H/2) *
      (n*((m J t:ℝ)^2*(b t:ℝ)^60) +
       ∑ j : (BinaryUpper.batch y (first (B:=B))).I, exp (-(8*log (m J t))) / lo j.1)/16 +
    (seed H/2) *
      (∑ _ : (RampTicket.stage J t y hr (m J t+extra) H).I, exp (-(15:ℝ))/(seed H/4))/16
      ≤ (n:ℝ)/2 := by
  have mp : (0:ℝ) < m J t := by exact_mod_cast m_pos J t
  have bp : (0:ℝ) < b t := by exact_mod_cast b_pos t
  have xp : (0:ℝ) < X J t := by exact_mod_cast X_pos J t
  have b1 := BinaryUpper.first_bound initial (by omega)
  have hf : 0 ≤ ∑ a : Piece B, 1/lo a := sum_nonneg fun a _ =>
    (one_div_pos.mpr ((half_pos (center_pos a)).trans_le (half_le_lo a))).le
  have short :
      (∑ j : (BinaryUpper.batch y (first (B:=B))).I, exp (-(8*log (m J t))) / lo j.1) =
        n * (1/(m J t:ℝ)^8 * (∑ a : Piece B, 1/lo a)) := by
    rw [exp_neg,show 8 * log (m J t) = ((8:ℕ):ℝ)*log (m J t) by norm_num,
      exp_nat_mul,exp_log mp]
    simp_rw [show ∀ x : ℝ, ((m J t:ℝ)^8)⁻¹ / x = ((m J t:ℝ)^8)⁻¹ * (1/x) from fun x => by ring]
    rw [←mul_sum,BinaryUpper.batch_sum]
    ring
  have long :
      (∑ _ : (RampTicket.stage J t y hr (m J t+extra) H).I, exp (-(15:ℝ))/(seed H/4)) =
        n * (exp (-(15:ℝ))/(seed H/4)) := by
    change (∑ _ : Fin n, exp (-(15:ℝ))/(seed H/4)) = _
    simp
  rw [short,long]
  have eq : seed H/2 * (n * (exp (-(15:ℝ))/(seed H/4))) / 16 =
      n * exp (-(15:ℝ))/8 := by
    have h := seed_pos H
    field_simp
    ring
  rw [eq]
  have le := exp_le_one_iff.mpr (by norm_num : -(15:ℝ) ≤ 0)
  have tot := mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg n)
  have nn : 0 ≤ (n:ℝ)*((m J t:ℝ)^2*(b t:ℝ)^60)+
      n * (1/(m J t:ℝ)^8 * (∑ a : Piece B, 1/lo a)) := by positivity
  have two := mul_le_mul_of_nonneg_right (terminal_ratio hj hH).le nn
  have tail := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)
  linarith only [tot,two,tail,Nat.cast_nonneg (α:=ℝ) n]

end RampSingleBand
end
