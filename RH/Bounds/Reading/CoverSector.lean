module
public import RH.Certificates.Elimination.CoverTest
public import RH.Certificates.Unified.UnifiedForms
public import RH.Certificates.Unified.LogPages
public import RH.Bounds.Replay.PeakBook
public import RH.Certificates.Unified.RationalMove
public import RH.Prices.Rules.ProductFormula
public import RH.Coefficients.Sectors.Defs
public import RH.Digits.Arithmetic.RatIntegerLine
public import RH.Prices.Places.Slopes.RationalSites
public import RH.Prices.Height.Spec
public import RH.Prices.Joint.Relay
public import RH.Prices.Places.Extension.PrimeBase
public import RH.Bounds.Reading.Extension
public import RH.Prices.Supply.Driver
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Prices.Rules.Defs
public import RH.Bounds.Reading.ExactFinal
public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Digits.Labels.CenteredPrice
import RH.Bounds.PrimePowers.Readout.Defs
import RH.Coefficients.Bose.Coeff
import RH.Coefficients.Sectors.Basic

/-! A strict excess of the pressure over the central tensor is a
disjunction of affine inequalities. The degree, layout, integer entries,
and threshold of each comparison are determined before pricing. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified.Observation
variable {E : Type} [Finite E]

def centerRaw (K : Subfield ℂ) (V : View Plane E) : Raw K Plane :=
  Raw.of V.center.layout (V.center.expand (1 : E → K))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified.Observation
