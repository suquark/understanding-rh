module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Compatibility.HScale
public import RH.Digits.Arithmetic.RatIntegerLine
public import RH.Tensor.Identities.FusionTable
public import RH.Coefficients.Sectors.Basic
import RH.Prices.Views.Push
import RH.Tensor.Scalars.Value

/-! The comparison at an arbitrary integral tensor uses the actual P column
and H column of the same demand. The coefficients determine the
expanded integer column before the row is selected. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]
open Activation Graded
variable {L X I : Type} [Finite L] [Finite X] [Finite I]
def observation (u : Unified.Row K) (A : Graded K L X I) (n : ℕ) (d : Deg X I) :=
  let Y := A.sectorView n d
  (u.H (ticket Y.layout (Y.expand (A.sector n d))) + A.score d) / n

end Certified.RationalRead.LocalBound.FiniteDemand
end
