-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.PrimePowers.Schedule.TermShift
public import RH.Bounds.PrimePowers.Balance.SectorCenter
import RH.Coefficients.Bose.Basic
import Mathlib.Tactic.FieldSimp

/-! Shift one family of sensors at a time. At an intermediate shift
use the same sector at the two endpoints before taking the finite replies. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
namespace RampTerminal
open Activation Graded Gain Primes Panel
variable {K : Subfield ℂ} [NumberField K]
    (Z : Kit K) (i : ℚ →+* K)
    {L : Type} [Fintype L] (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

open RampGeo.Split
variable (T : Sensors (𝓞 ℚ) L) {z : ℝ}

theorem rough_point (hz : 0 < z) :
    ∃ c, Costs (plus Z) (point i V S z) (point i V T z) c := by
  refine ⟨_,cold_complete Z i V S T S.z (fun _ => 0) (fun j => (S.masks j).profile)
    (fun j => S.neg j) ?_ (fun j => ⟨j,rfl,le_rfl⟩) hz⟩
  intro j
  rw [← Pair.pl_zero]
  exact .tap (.center _)

theorem advance {a b : T.I → ℝ} {Δ θ c : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hz : 0 < z) (hd : 0 < Δ)
    (ht : 0 < θ) (diff : ∀ j, a j - b j = θ*Δ)
    (hot : Costs (plus Z) (point i V (S ++ T.lower b) z)
      (point i V (S ++ T.lower a) z) c) :
    Costs (plus Z) (point i V (S ++ T.lower a) z)
      (point i V (rows S T a Δ) z) (c/θ) := by
  obtain ⟨d,rough⟩ := rough_point Z i V (S ++ T.lower a) (rows S T a Δ) hz
  erw [←rows_zero S T a] at rough hot ⊢
  erw [←rows_zero S T b] at hot
  exact merge_prices ht (mix i V S T ha hb hd diff z) rough hot (Costs.refl _ _)

end RampTerminal
end
