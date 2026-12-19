module
public import RH.Supplement.Residues.LiftIssue
public import RH.Supplement.Residues.CommonScale
public import RH.Bounds.Assembly.DemandBudget
public import RH.Bounds.PrimePowers.Sector.SectorActual
public import RH.Bounds.Cold.IceWidth

/-! The actual rational copy, including the single-prime comparison.
The numerical program never needs this copy or its filter. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

namespace Work
open OAI.NumberTheory.ExtendedRiemannHypothesis
local instance nf : NumberField rationals := NumberField.of_ringEquiv ℚ rationals identify
local instance pb : PrimeBase rationals := PrimeBase.of_equiv identify

noncomputable def ground := ShortFit.allowedKit rationals
noncomputable def reduction (p : Nat.Primes) :=
  (Int.castRingHom (ZMod p.val)).comp Rat.integerIndex.toRingHom

open Certified.RationalRead

noncomputable def localSheet (p : Nat.Primes) : Visit.Sheet rationals p.val :=
  let v : ↥((unitJob {p}).task identify).primes :=
    (unitJob {p}).lift identify ⟨p,Finset.mem_singleton_self _⟩
  ⟨ground, identify, identify.toRingHom.comp (algebraMap (𝓞 ℚ) ℚ), reduction p,
    (unitJob {p}).task identify, v, rfl⟩

noncomputable def reference (p : Nat.Primes) := (localSheet p).scaledPair

def trueFor (p : Nat.Primes) (t : Request p.val) : Prop :=
  Admitted t identify (reference p)

variable (b : Work)

def legal : Prop := ∀ p t, (⟨p,t⟩ : Order) ∈ b.jobs → trueFor p t

theorem licensed (ok : b.legal) : b.supported identify ground := by
  intro p _
  exact ⟨_,_,_,_,reference p,ok p⟩

theorem exists_level (d : ℕ) (ok : b.legal) :
    ∃ n, b.test (Grid.rounding d) n = true :=
  (b.stops _ identify (Grid.rounding_spec d).1 (b.licensed ok)).exists

def print (d : ℕ) (ok : b.legal) := b.start d (b.exists_level d ok)

theorem answers (d : ℕ) (ok : b.legal) :
    ∃ l x, b.print d ok = some (l,x) ∧
      b.Successful (Grid.rounding d) (b.first (Grid.rounding d) (b.exists_level d ok)) l x :=
  b.issued identify stock.1 stock.2 d (b.licensed ok)

end Work
end ExactPrice.Residue.Room
end
