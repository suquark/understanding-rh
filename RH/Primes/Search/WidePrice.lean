import RH.Primes.Search.WideScale
import RH.Primes.Bands.BinaryIntervalsScale

/-! The two end cells cost 2m/M on a primary interval and 2/M on a retained interval.
There are at most C of the former and 4CU of the latter, where m ≤ U.
The one-eighth sensor construction retains at least 1/128 of the
original logarithmic length. -/

open Real Finset Disk.Binary Disk.Binary.Intervals
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace RampWindow.Wide
variable {J t : ℕ} {A K : Band}

theorem scan_loss (ha : A.card ≤ C J t) (hk : K.card ≤ 4*C J t*U J t) :
    ((m J t:ℝ)*A.card + K.card) / (M J t:ℝ) ≤ 5/32 := by
  have mu : m J t ≤ U J t :=
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos (b_pos t) 100)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos (b_pos t) 2)))
  have am : m J t * A.card ≤ C J t * U J t := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul ha mu
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (M_pos ..)) (by norm_num)]
  rw [M,Nat.mul_assoc]
  rw [Nat.mul_assoc] at hk
  exact_mod_cast (show (m J t*A.card + K.card)*32 ≤ 5*(32*(C J t*U J t)) by omega)

theorem scan_price (sz : Size J t) (ha : A.card ≤ C J t) (hk : K.card ≤ 4*C J t*U J t)
    (la : A.logLength = log 2) (lk : cap/128 ≤ K.logLength) :
    ((↑(m J t+extra:ℕ):ℝ)*log 2)+32 ≤
      (m J t:ℝ)*((keep (m J t))^2 * A.logLength - (A.card:ℝ)*(2/M J t)) +
        ((keep (m J t))^2 * K.logLength - (K.card:ℝ)*(2/M J t)) := by
  have hm : (4:ℝ) ≤ m J t := by exact_mod_cast sz.four
  have pos : 0 < (m J t:ℝ) := Nat.cast_pos.mpr (m_pos ..)
  have room : (extra:ℝ)*log 2 + 36 ≤ cap/256 := by
    have margin : ((extra:ℝ)+72)*256 ≤ C₀ := by
      exact_mod_cast (show (extra+72)*256 ≤ C₀ by decide)
    have h := mul_le_mul_of_nonneg_right margin (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    unfold cap
    linarith only [h,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have loss := scan_loss ha hk
  have inv : 1/(m J t:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hm
  have low : (1:ℝ)/2 ≤ (keep (m J t))^2 := by
    unfold keep
    nlinarith only [inv]
  have paid : (m J t:ℝ)-2 ≤ (keep (m J t))^2 * m J t := by
    unfold keep
    field_simp
    nlinarith only [pos]
  have q := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have base := mul_le_mul_of_nonneg_right paid q
  have two := mul_le_mul low lk
    (div_nonneg cap_pos.le (by norm_num)) (sq_nonneg _)
  have both : ((m J t:ℝ)*A.card + K.card)*(2/M J t) ≤ 5/16 := by
    rw [← mul_div_assoc,mul_comm _ (2:ℝ),mul_div_assoc]
    linarith only [loss]
  rw [Nat.cast_add,la]
  linarith only [base,two,both,room,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end RampWindow.Wide
