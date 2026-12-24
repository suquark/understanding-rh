module
-- Modified for the binary proof of ordinary RH. See NOTICE and inventory/draft-changes.tsv.
public import RH.Bounds.PrimePowers.Sector.SectorAims
import all RH.Bounds.PrimePowers.Sensors.Bose
public import RH.Bounds.PrimePowers.Sensors.SensorMass
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sets
import all RH.Bounds.PrimePowers.Sensors.Sensor

/-! Sum the local rates of one fixed nonzero sector. At each
prime the same unheated family pays for the response. The largest
entry in the union of the finite reply lists suffices. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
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

def damped (h R : S.I → ℝ) (W m z : ℝ)
    (r : (pricedSectors i V S z).LiveTest) (u : Unified.Row K) :=
  seenRate i ((S.damp (fun j => m * (h j + R j)) (fun j => m * exp (-R j))
    (fun _ => m * exp (-W))).bose V)
    z r.val.1 r.val.2 u - S.dummy z

end Certified.RationalRead.LocalBound.FiniteDemand
end
