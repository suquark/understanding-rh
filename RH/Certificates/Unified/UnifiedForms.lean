-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Certificates.Unified.UnifiedRequests
public import RH.Prices.Station.Trial

/-! One family of finite problems. Every test eventually remains in the
list. A response need not extend any earlier response. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Certified.Watch OneTarget Filter Topology
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified
open Setting FiniteRows
variable {K : Subfield ℂ} [NumberField K]

/-- A request names its own target and only the tests it actually uses. -/
abbrev Bundle (K : Subfield ℂ) [NumberField K] :=
  Σ d : Task K, Finset (Item d) × Finset Edge

abbrev Form (Z : Kit K) := Finset (Slip Z) × Finset (Bundle K)

structure Row (K : Subfield ℂ) [NumberField K] where
  h : Page K
  P : ∀ d : Task K, Local d

def Row.H (u : Row K) : Page K := fun x => u.h x * Real.log 2

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified
end
