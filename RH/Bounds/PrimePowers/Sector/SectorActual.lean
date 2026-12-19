module
public import RH.Prices.Program.H17Cover
public import RH.Prices.Supply.Driver
public import RH.Prices.Height.Inputs

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
open Envelope FiniteRows

/-- Fix the rational copy used in the original comparison. -/
abbrev rationals := (algebraMap ℚ ℂ).fieldRange

def identify : ℚ ≃+* rationals := (algebraMap ℚ ℂ).rangeRestrictFieldEquiv

local instance nf : NumberField rationals := NumberField.of_ringEquiv ℚ rationals identify
local instance prime : PrimeBase rationals := PrimeBase.of_equiv identify

/-- The geometric tests and the joint bounds use the same kit of rules. -/
theorem stock : (ShortFit.allowedKit rationals).Seed ∧ PanelFunded (ShortFit.allowedKit rationals) := by
  exact ⟨Derivation.initial, Depth.cover⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
