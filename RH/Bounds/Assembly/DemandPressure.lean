-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Geometry.Sharing.Bounds.PaperRateRow
public import RH.Prices.Compatibility.HScale
public import RH.Bounds.Demand.FiniteCosts
public import RH.Bounds.PrimePowers.Readout.Defs
public import RH.Coefficients.Bose.Press

/-! Actual per-copy observations, before taking a supremum. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope
open NumberField
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness

variable {K : Subfield ℂ} {L α : Type} [Fintype α]
  (j : 𝓞 ℚ →+* K) (V : View Plane L) (M : α → Mask) (x : α → L → 𝓞 ℚ) (t : ℝ)

abbrev ints (i : ℚ →+* K) := i.comp (algebraMap (𝓞 ℚ) ℚ)

abbrev data := ((V.maskBose M x).map j).graded t

def rate [NumberField K] [Finite L] (a : (data j V M x t).LiveTest) (u : Unified.Row K) :=
  (data j V M x t).evaluation a u.H - ∑ i, (M i).dummy t

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
