module
-- Modified for the binary proof of ordinary RH. See NOTICE and inventory/draft-changes.tsv.
public import RH.Prices.Places.Sampling.JIncome
import all RH.Bounds.PrimePowers.Sensors.Cost
import all RH.Bounds.PrimePowers.Sensors.Sensor
public import RH.Bounds.Demand.FiniteCosts

/-! A hot comparison gets one fixed graded row and one place.
It has to exhibit finitely many rows on that child's page before
the market result u is read. -/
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

/-- For one requested degree the integer column, its layout and the
whole set of primes are fixed before looking at the row. -/
def original (z : ℝ) (r : (pricedSectors i V S z).LiveTest) : Probe.Column K :=
  Probe.sector i ((S.bose V).graded 1).coeff (pricedSectors i V S 1)
    (integer_coeff i (S.bose V) 1)
    r.val.1 r.val.2 r.prop.2

/- Once both sides read only the original row, the mesh can be dropped.
In particular the finite list chosen in Costs is independent of the mesh. -/
omit [PrimeBase K] in
lemma Probe.same_cost {α β : Type*} {A : α → Unified.Row K → ℝ}
    {B : β → Unified.Row K → ℝ} {c : ℝ} :
    Costs (Probe.series Z) (fun j y => A j y.2) (fun j y => B j y.2) c ↔ Costs (plus Z) A B c := by
  rw [← Probe.forget Z]
  simp only [Costs,eventually_map]

end Certified.RationalRead.LocalBound.FiniteDemand
end
