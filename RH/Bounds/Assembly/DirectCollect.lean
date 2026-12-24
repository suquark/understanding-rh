-- Modified for the binary proof. See NOTICE.
module
public import RH.Bounds.Assembly.DemandPocket
public import RH.Geometry.Sharing.Models.PaperLaw
public import RH.Geometry.Sharing.Bounds.PaperBose
public import RH.Bounds.PrimePowers.Readout.Change
public import RH.Bounds.Assembly.DemandPressure
public import RH.Certificates.Tables.BillSigns
public import RH.Bounds.Reading.CoverSector
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {p : ℕ} [Fact p.Prime] {ρ : 𝓞 ℚ →+* ZMod p}
    {Ω : Type*} {G : Filter Ω}

open Certified.RationalRead

def pairedAt (Z : Kit K) (w : ℚ ≃+* K) (j : 𝓞 ℚ →+* K) (ρ : 𝓞 ℚ →+* ZMod p) :=
  let q : Nat.Primes := ⟨p,Fact.out⟩
  let v : ↥((unitJob {q}).task w).primes :=
    (unitJob {q}).lift w ⟨q,Finset.mem_singleton_self _⟩
  paired Z j ρ w v rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
