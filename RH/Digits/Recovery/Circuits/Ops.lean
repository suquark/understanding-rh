module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Circuits.Square

/-!
# Fresh labels

Constructors and comparison lemmas for birth errors.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
open OAI.NumberTheory.Transcendence.Tensor

variable {S T : State} {b ε : ℝ}

/-! ### Fresh labels -/

variable {X : Type} [Finite X] [Nonempty X]

/-- Extend by new labels in `X`, with additional legs using both the
old and new labels. -/
def State.fresh (S : State) (V : View Plane (S.E × X)) : State :=
  State.mk (S.E × X) (S.view.comap Prod.fst ⊔ V)

/-- Inclusion into this extension. -/
def Hom.fresh (S : State) (V : View Plane (S.E × X)) : Hom S (S.fresh V) :=
  ⟨Prod.fst, fun _ _ _ h => ⟨h.1.1, fun he => congrArg Prod.fst (h.2 he)⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
