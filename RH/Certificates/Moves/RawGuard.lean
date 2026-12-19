module
public import RH.Certificates.Moves.RawPair
public import RH.Prices.Station.TrialRule

/-! All distance checks run on the supplied rational sites. Empty support
imposes no condition on the proposed price. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead.RawMove

variable {K : Subfield ℂ} (w : ℚ ≃+* K) (c : RawCode) (u : Fin c.m → Grid)

def close (q : ℚ) : Bool :=
  decide (∀ i, 0 ≤ q ∧ sqDistQ (c.site i) (u i) ≤ q^2)

theorem close_iff (q : ℚ) :
    close c u q = true ↔ ∀ i, dist (Survey.site (c.site i)) (Survey.site (u i)) ≤ q := by
  simp only [close,decide_eq_true_eq]
  refine forall_congr' fun i => ?_
  rw [← Rat.cast_nonneg (K:=ℝ), ← Rat.cast_le (K:=ℝ),sqDistQ_eq,Rat.cast_pow]
  exact ⟨fun h => (sq_le_sq₀ dist_nonneg h.1).mp h.2,fun h =>
    ⟨dist_nonneg.trans h,(sq_le_sq₀ dist_nonneg (dist_nonneg.trans h)).mpr h⟩⟩

end Certified.RationalRead.RawMove
end
