module
public import RH.Prices.Places.Sampling.JIncome
import all RH.Bounds.PrimePowers.Sensors.Cost
import all RH.Bounds.PrimePowers.Sensors.Sensor
public import RH.Bounds.Demand.FiniteCosts

/-! A hot comparison gets one fixed graded row and one place.
It has to exhibit finitely many rows on that child's page before
the market result u is read. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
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
  Probe.sector i ((S.bose V).graded 1 1).coeff (pricedSectors i V S 1)
    (integer_coeff i (S.bose V) 1)
    r.val.1 r.val.2 r.prop.2

def localRate (s : Finset Nat.Primes) (z τ : ℝ)
    (r : (pricedSectors i V S z).LiveTest) (p : ↥s) (u : ℕ × Unified.Row K) : ℝ :=
  ((original i V S z r).term s τ p u + (S.bose V).score z r.val.2)/r.val.1 - S.dummy z

/- Once both sides read only the original row, the mesh can be dropped.
In particular the finite list chosen in Costs is independent of the mesh. -/
omit [PrimeBase K] in
lemma Probe.same_cost {α β : Type*} {A : α → Unified.Row K → ℝ}
    {B : β → Unified.Row K → ℝ} {c : ℝ} :
    Costs (Probe.series Z) (fun j y => A j y.2) (fun j y => B j y.2) c ↔ Costs (plus Z) A B c := by
  rw [← Probe.forget Z]
  simp only [Costs,eventually_map]

def arrows (s : Finset Nat.Primes) (t z e : ℝ)
    {J : s → Type*} (Y : ∀ p, J p → Unified.Row K → ℝ) : Prop :=
  ∀ p : s, Costs (Probe.series Z) (fun r => localRate i V S s z (t/z) r p)
    (fun j u => Y p j u.2) e

def nextSectors (s : Finset Nat.Primes) (t z e : ℝ)
    (child : s → Sensors (𝓞 ℚ) L) : Prop :=
  arrows Z i V S s t z e (fun p => point i V (child p) z)

end Certified.RationalRead.LocalBound.FiniteDemand
end
