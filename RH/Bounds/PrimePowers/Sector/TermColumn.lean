-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.Places.Sampling.JDebit

/-! The sampled tensor and the task providing its local prices need
not be the same column. Each prime uses the task's own index. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
namespace Probe.Column
variable {K : Subfield ℂ} [NumberField K] [PrimeBase K]

def onTask (A P : Column K) (s : Finset Nat.Primes) (a : ℝ)
    (p : ↥s) (u : ℕ × Unified.Row K) :=
  a * u.2.P (P.task s a u.1) ((P.localAt s a p).current u.1) (A.sample u.1)

end Probe.Column
end Certified.RationalRead.LocalBound.FiniteDemand
