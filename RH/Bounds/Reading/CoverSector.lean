-- Modified for the binary proof. See NOTICE.
module
public import RH.Certificates.Elimination.CoverTest
public import RH.Certificates.Unified.UnifiedForms
public import RH.Certificates.Unified.LogPages
public import RH.Bounds.Replay.PeakBook
public import RH.Certificates.Unified.RationalMove
public import RH.Tensor.Scalars.Defs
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
public import RH.Digits.Arithmetic.Width
public import RH.Geometry.Width.Width
public import Mathlib.LinearAlgebra.Lagrange
public import RH.Bounds.PrimePowers.Readout.Read
public import RH.Coefficients.Masks.Reindex
public import RH.Coefficients.Masks.Integrable
public import RH.Bounds.PrimePowers.Readout.Join
public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Digits.Labels.CenteredPrice
import RH.Bounds.PrimePowers.Readout.Defs
import RH.Coefficients.Bose.Coeff
import RH.Coefficients.Sectors.Basic

/-! The central tensor has one basis term per label, with coefficient
one. The full label at the origin distinguishes the terms before
any sector prices are compared. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified.Observation
variable {E : Type} [Finite E]

def centerRaw (K : Subfield ℂ) (V : View Plane E) : Raw K Plane :=
  Raw.of V.center.layout (V.center.expand (1 : E → K))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified.Observation
