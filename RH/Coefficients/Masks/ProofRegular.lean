module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Masks.ProofModel
public import RH.Geometry.Approximation.Hinge

/-!
# Regular models and finiteness

A regular model has strictly lower intercept on a tapped form
than on each row it uses, with the exception that we allow equal
pairs (both site and intercept must agree). To bound pressure from
above we can tap the constituent coordinates instead, reducing to
independent scalar models. Those are finite by the increment principle
and finiteness of a single wire.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]

/-- Comparison of pairs for regularity. -/
def Below (a b : Pair) : Prop := a = b ∨ a.b < b.b

lemma Below.le {a b : Pair} (h : Below a b) : a.b ≤ b.b := by
  rcases h with rfl | h
  · exact le_rfl
  · exact h.le

lemma Below.refl (a : Pair) : Below a a := .inl rfl

/-- Regular placements respect the dependency of each form
on the row coordinates. -/
def Regular (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : Prop :=
  ∀ i y, A i y ≠ 0 → Below (a i) (r y)

lemma Regular.join {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    {b : J → Pair} {B : J → Y → R} (ha : Regular r a A) (hb : Regular r b B) :
    Regular r (Sum.elim a b) (Sum.elim A B) :=
  fun
  | .inl i => ha i
  | .inr j => hb j

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
