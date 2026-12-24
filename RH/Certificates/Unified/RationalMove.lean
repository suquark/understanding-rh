-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Certificates.Unified.UnifiedBase
public import RH.Prices.Program.FusionLocal
public import RH.Prices.Rules.Movement
public import RH.Bounds.Reading.Extension
public import RH.Tensor.Cost.Tensor
public import RH.Prices.Rules.Soft
public import RH.Prices.Rules.Basic

/-! Approximate each coordinate independently. A table with N entries
loses at most log N times the largest displacement of any site. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified
open Setting FiniteRows

variable {K : Subfield ℂ} [NumberField K] {P H : Page K}
    {B : Finset Plane} {X : Type} [Finite X]

def stepTo (n : ℕ) := Survey.site ∘ mesh n

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified
end
