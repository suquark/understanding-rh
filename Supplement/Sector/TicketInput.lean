import RH.Digits.Recovery.PaymentEnd
import RH.Bounds.PrimePowers.Readout.SingleRecovery
import RH.Certificates.Unified.BinaryListsKit

/- Inputs to the ordinary digit-sector search. Scores have already been divided
   by the positive temperature. A row degree carries the negative intercept. -/
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Certified Certified.Watch OneTarget ExactPrice

namespace TicketInput

structure Placed (L : Type) where
  sites : Finset Grid
  color : Grid → L → ℕ

def Placed.Names {L : Type} (p : Placed L) (V : View Plane L) : Prop :=
  ∀ u x y, V.rel u x y ↔ ∀ g ∈ p.sites, Survey.site g = u → p.color g x = p.color g y

structure Profile (I : Type) where
  tap : I → Grid
  row : I → Grid
  tapCost : I → Amount
  rowCost : I → Amount

def Profile.Names {I : Type} (p : Profile I) (k : ℝ) (row loc : I → Pair) : Prop :=
  ∀ i, Survey.site (p.tap i) = (loc i).site ∧ Survey.site (p.row i) = (row i).site ∧
    (p.tapCost i).val = (loc i).b / k ∧ (p.rowCost i).val = -(row i).b / k

/-- The arguments after a label are power indices, then row indices. -/
abbrev Coeff (L I : Type) := L → (I → ℕ) → (I → ℕ) → ℤ

def Correct {K L I : Type} [Field K] (read : Coeff L I) (B : Graded K L I I) : Prop :=
  ∀ l (d : Graded.Deg I I), (read l d.2 d.1 : K) = B.coeff l d

end TicketInput
