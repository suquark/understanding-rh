module
public import RH.Digits.Progress.DemandPairLedger
import all RH.Digits.Addition.Estimates
import all RH.Digits.Addition.Successor
import RH.Digits.Arithmetic.Residue
import RH.Geometry.Width.Width
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open Certified Certified.Watch Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Primes Activation.LowSensors Observation
open PriceDescent.Window Thermal.Witness Resonance 
private theorem credit_for_split {q : ℕ} {sa : ScaleParams} {s : Scale q sa} (d : Digit s) :
    credit s.N d.j / 256 + 4 / d.R ≤ credit s.N (d.j + 1) / 256 := by
  have ht : d.τ ≤ 1/1024 := by
    rw [Digit.τ,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      _ = (2:ℝ)^10 := by norm_num
      _ ≤ d.r^10 := by gcongr; exact (max_le_iff.mp d.r_lower).1
  have h := mul_le_mul_of_nonneg_left ht d.τ_pos.le
  rw [div_eq_mul_inv 4, ← d.τ_sq]
  linarith only [h,credit_step_τ d]

variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K] 
  {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa}
  {J : Ice G (ZMod Q.q)} {plan : Plan} {r : ReadFrame} {D n : ℕ}
  {E ι : Type} [Finite E] [Fintype ι] {V : View Plane E}
  {a : ι → Low Q E} {y w : Fin n → E → 𝓞 ℚ}

variable {Z : Kit K} {d : Digit s} {F : Type}

/-- The credit increment reserves one error of size 1/N² per depth, even
after the normalized carry penalty is paid. -/
private theorem schedule_finite (Q : DigitPrime ℚ) (plan : Plan) {s : Scale Q.q sa}
    (d : Digit s) :
    quota Q plan s (d.j+1) + 1/((s.N^2:ℕ):ℝ) ≤
      quota Q plan s d.j + (apertureMass * log Q.q - d.τ * penalty Q) := by
  let m := (s.N : ℝ) - d.j
  have mp : 0 < m := sub_pos.mpr (by exact_mod_cast d.lt)
  have mr : m ≤ d.r := by
    by_cases hd : d.low
    · rw [d.r_low hd]
      have hm : 1 ≤ (s.m : ℝ) := by exact_mod_cast s.m_pos
      exact (sub_le_self _ (by positivity)).trans <|
        s.N_le.trans (pow_le_pow_right₀ hm (by decide))
    · rw [d.r_high hd]
      exact le_add_of_nonneg_right (by positivity)
  have r2 : 2 ≤ d.r := (max_le_iff.mp d.r_lower).1
  have scale : 2*m^2 ≤ d.r^10 := by
    calc
      _ ≤ d.r * d.r^2 := mul_le_mul r2 (pow_le_pow_left₀ mp.le mr 2)
        (by positivity) (zero_le_one.trans d.one_le_r)
      _ = d.r^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ d.one_le_r (by decide)
  have cost : 2*d.τ ≤ 1/m^2 := by
    rw [Digit.τ,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact scale
  have ε : 1/((s.N^2:ℕ):ℝ) ≤ 1/m^2 := by
    rw [Nat.cast_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ mp.le (sub_le_self _ (by positivity)) 2)
  have twice : 2 ≤ penalty Q := by
    have hq : 1 ≤ (Q.q:ℝ) := by exact_mod_cast Q.prime_q.pos
    unfold penalty
    linarith only [log_nonneg hq]
  have main : d.τ + (1/((s.N^2:ℕ):ℝ))/2 ≤ credit s.N (d.j + 1) - credit s.N d.j := by
    have h : credit s.N d.j + 1/m^2 ≤ credit s.N (d.j+1) := credit_step d.lt
    linarith only [cost,ε,h]
  have gain := mul_le_mul_of_nonneg_right main (penalty_nonneg Q)
  have reserve := mul_le_mul_of_nonneg_left twice
    (show 0 ≤ 1/((s.N^2:ℕ):ℝ) by positivity)
  unfold quota
  rw [Nat.cast_add, Nat.cast_one]
  linear_combination gain + reserve / 2

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
