-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Sampling.JSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe
open Window

variable {K : Subfield ℂ} [NumberField K]

/-- Bound the price at the actual positions, with exactly the chosen
absolute value on coefficients. The logarithmic allowance may be negative. -/
theorem moving (Z : Kit K) (w₀ : ℚ ≃+* K) (v : Track K)
    {a : ℝ} (ha : 0 < a) (hv : v.At a) {X : Type} [Finite X]
    (L : Layout Plane X) (T : X → K) (nz : T ≠ 0) {c : ℝ}
    (g : ∀ i, Heat.av v.val.isNonarchimedean ha (T i) ≤ exp c)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in series Z, (varying Z w₀ v ha hv).real L T u ≤
      u.2.H (ticket L T) + c + δ := by
  have cap : Live.lower v.val.abv (Live.of L T nz) ≤ c/a := by
    apply WithBot.coe_le_coe.mp
    rw [Live.lower_of]
    apply logSup_le
    intro i
    by_cases e : T i = 0
    · simp [e,logBot_zero]
    rw [logBot_of_ne_zero (v.val.abv.ne_zero e)]
    apply WithBot.coe_le_coe.mpr
    rw [le_div_iff₀ ha,mul_comm,← Heat.log_av v.val.isNonarchimedean ha]
    exact (log_le_log ((Heat.av v.val.isNonarchimedean ha).pos e) (g i)).trans_eq (log_exp _)
  have k := (le_div_iff₀ ha).mp cap
  filter_upwards [ceiling Z v ha hv (Live.of L T nz) hd] with u h
  rw [Family.on_live _ L T nz]
  change reading v a u (Live.of L T nz) ≤ _
  change _ ≤ u.2.H (ticket L T) + δ + _ at h
  linarith only [h,k]

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
