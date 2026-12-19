module
public import RH.Bounds.PrimePowers.Balance.SectorCenter
public import RH.Bounds.PrimePowers.Low.GridSensor
import all RH.Bounds.PrimePowers.Low.GridSensor

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Filter Topology Real NumberField Primes Unified.Observation
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)

theorem simple_start (Q : DigitPrime ℚ) (sa : ScaleParams) (C : ℕ)
    (s : Scale Q.q sa) (h : lowCut Q.q sa.J C ≤ s.b)
    {E ι : Type} [Fintype ι] (lows : ι → Low Q E) :
    ∃ w : Resolution, w.η = 1/((s.b:ℝ)*(s.b^(sa.J*C))^3) ∧
      w.Tuned (log Q.q) ((s.m:ℝ)^C) s.b ∧
      ∀ a, (w.sensors lows).Covers (lows a).x Q.q (lows a).v := by
  let d := sa.J * C
  obtain ⟨h,hk⟩ := max_le_iff.mp h
  obtain ⟨hb,hl⟩ := max_le_iff.mp h
  have hb' : 32 ≤ (s.b : ℝ) := by exact_mod_cast hb
  have hl' : 24 * log Q.q ≤ s.b := by
    have hp : 0 < (Q.q:ℝ) := by exact_mod_cast Q.prime_q.pos
    have hh : 24 * (Q.q:ℝ) ≤ s.b := by exact_mod_cast hl
    exact (mul_le_mul_of_nonneg_left (Real.log_le_self hp.le) (by norm_num : (0:ℝ) ≤ 24)).trans hh
  have hk' : (((8*d+4:ℕ):ℝ)^2) ≤ s.b := by exact_mod_cast hk
  obtain ⟨r,he,ht⟩ := Resolution.at_mesh d hb' hl' hk'
  have ht' : r.Tuned (log Q.q) ((s.m : ℝ) ^ C) s.b := by
    rw [s.m_eq, Nat.cast_pow, ← pow_mul]
    exact ht
  have reach (i) := (r.covers_near lows i).covers (pow_pos r.pos 2).le
  exact ⟨r,he,ht',reach⟩

theorem start_program [IntegralChart ℚ] (Q : DigitPrime ℚ) (sa : ScaleParams) (C : ℕ)
    (s : Scale Q.q sa) (r : Resolution)
    (he : r.η = 1/((s.b:ℝ)*(s.b^(sa.J*C))^3))
    (ht' : r.Tuned (log Q.q) ((s.m:ℝ)^C) s.b)
    {E ι : Type} [Fintype E] [Nonempty E] [Fintype ι] {n : ℕ}
    (V : View Plane E)
    {lows : ι → Low Q E} {y : Fin n → E → 𝓞 ℚ}
    (ha : LowOK V n lows ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 50) ((s.m : ℝ) ^ C))
    (done : ∀ [IntegralChart ℚ] (b : Resolution),
        High.JointWidth s V (b.sensors lows) y (b.η^2/2)) :
    let S := r.sensors lows
    (∀ t > 0, Costs (plus Z) (point i V S t)
      (fun (_:Unit) u => u.H (centerRaw K V).obj) (OAI.NumberTheory.ExtendedRiemannHypothesis.charge lows + n)) ∧
    Shared Z i V S (n * ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60)) ∧
    (High.JointWidth s V S y (High.lowWidth s.b s.m C)) := by
  refine ⟨?_,?_,?_⟩
  · have fee := install_three_quarters Z i V ht' ha
    refine fun t ht => ((fee t ht).trans (no_sensors Z i V t)).mono ?_
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · apply shift_shared Z i V ht' ha
    refine (reserve (Nat.cast_nonneg n) (by exact_mod_cast s.m_pos) ht'.large).trans ?_
    have hb' : 1 ≤ (s.b : ℝ) := by linarith only [ht'.large]
    gcongr
    norm_num
  · have width : ((High.lowWidth s.b s.m C):ℝ) = r.η^2/2 := by
      rw [he,s.m_eq]
      unfold High.lowWidth
      push_cast
      rw [← pow_mul (s.b:ℝ) sa.J C]
    rw [width]
    exact done r

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
end
