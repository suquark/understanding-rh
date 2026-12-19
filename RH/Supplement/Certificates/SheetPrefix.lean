module
public import RH.Supplement.Certificates.Sheet.SheetRows
public import RH.Prices.Places.Joint.PayerRows

/-! The same joint inequality can be read from any checked answer on
a large enough numbered prefix, even if the caller has added other
constraints first. There is no rate of convergence to choose. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound
namespace ExactPrice.Payments.Print

open Sheet Certified.RationalRead.LocalBound.FiniteDemand

variable (bs : List Issue.Panel)
def cut := Sheet.stage (bs.map includeBounds)

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)

theorem enough {y : Readings K} {n : ℕ} (hn : cut bs ≤ n)
    (ok : fits w (prefixAt n) y) :
    ∀ b ∈ bs, Balanced b (Algebraic.columns (response y) ∘ Issue.decode w) := by
  rw [fits,Test.rename_ok,sheet,Test.holds] at ok
  exact fun _ mem => balanced _ _ (issued _ hn ok.2 (List.mem_map_of_mem mem))

include w in
theorem late (g : GroundInput) {n : ℕ} {l : List Amount} (hn : cut bs ≤ n)
    (ok : Certificate.check (g.grow n) l = true) :
    let r := read (answer (g.grow n) l)
    (∀ b ∈ bs, Balanced b r) ∧
    (∀ b, includeBounds b ∈ g.arithmetic → Balanced b r) := by
  refine ⟨?_,fun b h => Payments.check w ok b (List.mem_append_left _ h)⟩
  rw [Payments.entry w]
  exact enough bs w hn (trim w g n (Certificate.confirmed w ok))

end ExactPrice.Payments.Print
end
