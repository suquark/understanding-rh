module
public import RH.Prices.Places.Sampling.JSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe
open Window

variable {K : Subfield ℂ} [NumberField K] {w : AbsoluteValue K ℝ}

/-- The local reading of integral coefficients is bounded by the
global price of the same array, on the same row of the table. -/
def CeilingOn (Z : Kit K) (v : FinPlace K)
    (r : Family (series Z) w (id : Plane → Plane)) :=
  ∀ {Y : Type} [Finite Y] (L : Layout Plane Y) (T : Y → K), T ≠ 0 →
    (∀ i, v.abv (T i) ≤ 1) → ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ u in series Z, r.real L T u ≤ u.2.H (ticket L T) + δ

theorem moving (Z : Kit K) (w₀ : ℚ ≃+* K) (v : Track K) :
    CeilingOn Z v.val (varying Z w₀ v) := by
  intro Y _ L T nt hi δ hd
  have ng : Live.lower v.val.abv (Live.of L T nt) ≤ 0 := by
    apply WithBot.coe_le_coe.mp
    rw [Live.lower_of]
    apply logSup_le
    intro i
    exact (logBot_mono (v.val.abv.nonneg _) (hi i)).trans_eq logBot_one
  filter_upwards [ceiling Z v (Live.of L T nt) hd] with u h
  rw [Family.on_live _ L T nt]
  exact h.trans (add_le_of_nonpos_right ng)

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
