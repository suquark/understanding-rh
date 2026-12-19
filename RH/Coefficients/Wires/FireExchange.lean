module
public import RH.Coefficients.Weights.FireRadius
public import RH.Coefficients.Family.SectorFamilyExchange
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R L X Y : Type} [CommRing R]

namespace Paper
variable (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (hj₀ : ∀ x, v₀ (j₀ x) ≤ 1) {t : ℝ} (ht : 0 < t)
include hnv hj₀ ht

theorem finite_tap (L : Type) [Finite L] : TapRadius (P.readout j₀ t hnv (L:=L)) := by
  intro X _ T a z g ρ h hr hr0 hball hh w
  exact fire_tap_radius P j₀ hnv hj₀ ht hr hr0 hball hh w

end Paper
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.Scalar
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [Fact p.Prime]
variable {D : LocalData R K p} {P H : AbsoluteValue K ℝ} {t : ℝ}

theorem cold_integral (s : D.Scalar t P H) (x : R) : H (D.φ x) ≤ 1 := by
  by_contra! e
  have h := Real.log_pos e
  rw [s.scaled] at h
  exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (D.fits s.pos).1.le
    (Real.log_nonpos (P.nonneg _) (s.integral _)))

theorem cold_ultra (s : D.Scalar t P H) : IsNonarchimedean H := by
  intro x y
  by_cases e : x+y = 0
  · rw [e, map_zero]
    exact (H.nonneg _).trans (le_max_left ..)
  have mono {z : K} (hz : P (x+y) ≤ P z) : H (x+y) ≤ H z := by
    have h : 0 < P z := (P.pos e).trans_le hz
    have h' : z ≠ 0 := P.pos_iff.mp h
    rw [← Real.log_le_log_iff (H.pos e) (H.pos h'),s.scaled,s.scaled]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (P.pos e) hz) (D.fits s.pos).1.le
  exact le_max_iff.mpr ((le_max_iff.mp (s.ultra x y)).imp mono mono)
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.Scalar
end
