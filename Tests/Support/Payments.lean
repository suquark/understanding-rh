-- Modified for the binary construction. See NOTICE.
module
public import RH.Prices.Places.Joint.PayerRows
public import Supplement.Sector.Readings

/-! A direct check of the charges printed by the optional joint solver. -/

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments

open Certified.RationalRead.LocalBound.FiniteDemand
open Filter

abbrev answer := Certificate.answer

def solve (g : GroundInput) := Certificate.issue (augment g)

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)
variable {Z : Kit K} {g : GroundInput} {l : List Amount}

theorem entry (g : GroundInput) (l : List Amount) :
    ExactPrice.read (answer g l) =
      Algebraic.columns (response (Certificate.decodeAt w g l)) ∘ Issue.decode w :=
  Certificate.answer_ok w g l

include w in
theorem received (ok : Certificate.check (augment g) l = true) :
    Meets g (ExactPrice.read (answer (augment g) l)) := by
  rw [entry w]
  apply meet
  rw [← Test.rename_ok]
  exact Certificate.confirmed w ok

include w in
theorem solved (h : solve g = some l) :
    Certificate.check (augment g) l = true ∧
    ∀ b ∈ g.arithmetic, Balanced b (ExactPrice.read (answer (augment g) l)) := by
  have ok := Certificate.verified h
  exact ⟨ok,(received w ok).arithmetic⟩

include w in
theorem total [PrimeBase K] (seed : Z.Seed) (funded : PanelFunded Z) (g : GroundInput) :
    ∃ l, solve g = some l ∧ Certificate.check (augment g) l = true ∧
      ∀ b ∈ g.arithmetic, Balanced b (ExactPrice.read (answer (augment g) l)) := by
  obtain ⟨u,h⟩ := Certificate.printed w seed funded (augment g)
  exact ⟨u,h,solved w h⟩

end ExactPrice.Payments
end
