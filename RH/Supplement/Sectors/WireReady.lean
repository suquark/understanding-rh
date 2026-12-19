module
public import RH.Supplement.Sectors.WireField
public import RH.Bounds.PrimePowers.Sector.SectorActual

/-! Produce the joint list from raw parameters. Compare any submitted response with that very list. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments.IssuedLevel
open Certified.RationalRead.LocalBound.FiniteDemand

open Channel

namespace Signal

variable (jobs : List RationalRead.Job) (A : List Ask) (m : ℕ) (g : GroundInput)

local instance nf : NumberField rationals := NumberField.of_ringEquiv ℚ rationals identify
local instance prime : PrimeBase rationals := PrimeBase.of_equiv identify

def run : List Amount := (Certificate.issue (askAll jobs A m g)).get
  (Option.isSome_iff_exists.mpr (Certificate.printed identify stock.1 stock.2 _))

theorem issued :
    Certificate.check (askAll jobs A m g) (run jobs A m g) = true := by
  apply Certificate.verified
  exact (Option.some_get _).symm

variable (N R r : ℕ) (x z : Plane) (hx : WireSheet.inside R x) (hz : WireSheet.inside R z)
    (k : ℕ) (hk : 0 < k) (cap : k ≤ N)

include hx hz cap in
theorem checked {l : List Amount} (ok : Certificate.check (printAll N R r jobs g) l = true)
    (j : RationalRead.Job) (hj : j ∈ jobs) (p : ↥j.primes) :
    let m := precision N R r
    let read := Certificate.fetch (printAll N R r jobs g) l
    |(charge j p read (probeAt m x z k hk)).val -
      dist x z * Real.log k| ≤ 1/((r:ℝ)+1) := by
  let w := identify
  have h := real_line N R r x z hx hz k hk cap jobs g w (Certificate.confirmed w ok) j hj p
  intro m read
  have ll : read = Certificate.decodeAt w (printAll N R r jobs g) l ∘ Issue.decode w :=
    funext (Certificate.fetch_ok w _ _)
  rw [ll]
  exact h

end Signal
end ExactPrice.Payments.IssuedLevel
end
