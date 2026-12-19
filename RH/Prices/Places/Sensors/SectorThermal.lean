module
public import RH.Bounds.PrimePowers.Sector.SectorFloor
public import RH.Bounds.PrimePowers.Gain.Thermal
public import RH.Bounds.PrimePowers.Gain.Path
public import RH.Bounds.PrimePowers.Sensors.ProductFormula
public import RH.Coefficients.Exchange.Defs
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Phase.Defs

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]
open NumberField Activation Graded
variable [PrimeBase K] (Z : Kit K)
variable {L : Type} [Fintype L]
variable (i : ℚ →+* K) {s : Finset Nat.Primes}
variable (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

open Gain Primes Run

/-- Exact form of the old path and tag certificate for one finite
place of the rational field. -/
def Tagged (v : FinPlace ℚ) {ι : Type} (z : ι → L → 𝓞 ℚ)
    (B : ι → TagRequest) (a : ℚ) : Prop :=
  ∃ (Y : Type) (U : Bose v.whole L Y) (e : _ → Y),
    ((S.map v.toWhole).bose V).Path U e a ∧
    ∀ j, (B j).order ≤ v.resPrime.val ∧
      ∃ l, U.Tag v.resPrime.val (B j).order (Signal.C (v.toWhole ∘ z j)) l ∧ (B j).condition l

lemma cool_eventually (t w : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ z : ℝ in atTop, t/z * w ≤ e := by
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (t*w/e)] with z hz h
  rw [div_mul_eq_mul_div, div_le_iff₀ hz]
  exact (div_le_iff₀' he).mp h

end Certified.RationalRead.LocalBound.FiniteDemand
end
