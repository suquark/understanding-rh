import RH.Supplement.Certificates.SheetAll

/-! The finite arithmetic checks survive the same ordered prefix that the
ordinary RH proof uses. The prefix can also take any additional geometric
test list. In particular a later batch requires no additional price oracle. -/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Payments.Sparse

local instance : NumberField rationals := NumberField.of_ringEquiv ℚ rationals identify
local instance : PrimeBase rationals := PrimeBase.of_equiv identify

def onBatch (g : GroundInput) (ds : List Sheet.Data) (k : ℕ) :
    Option (GroundInput × List Amount) := do
  let bs ← Sheet.compile ds
  let n := g.grow (Print.cut bs+k)
  let l ← Certificate.issue n
  return (n,l)

theorem produces (g : GroundInput) (ds : List Sheet.Data) (k : ℕ)
    (h : ∀ a ∈ ds, a.compile.isSome = true) :
    ∃ n l, onBatch g ds k = some (n,l) ∧
      Certificate.check n l = true ∧
      (∀ a ∈ ds, ∃ j, Report a j (read (Payments.answer n l))) ∧
      ∀ b, includeBounds b ∈ g.arithmetic → Balanced b (read (Payments.answer n l)) := by
  have ok : (Sheet.compile ds).isSome = true := (total_map _ _).mpr h
  obtain ⟨bs,e⟩ := Option.isSome_iff_exists.mp ok
  let i := Print.cut bs + k
  let n := g.grow i
  obtain ⟨l,passed⟩ := Certificate.printed identify stock.1 stock.2 n
  have good := Certificate.verified passed
  have large : Print.cut bs ≤ i := Nat.le_add_right ..
  refine ⟨n,l,?_,good,on_prefix ds e g large good,
    (Print.late bs identify g large good).2⟩
  unfold onBatch
  rw [e]
  change (Certificate.issue n).bind (fun q => some (n,q)) = _
  rw [passed]
  rfl

end ExactPrice.Payments.Sparse
