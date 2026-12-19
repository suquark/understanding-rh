module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Masks.ProofRegular

/-!
# Extrusion

We prove an extrusion formula for regular linear models, directly
for the given price (also in thermal applications). This is
`r:extrusion`, replacing the use of homogeneity with a midpoint
argument. Duplicating a complete family of taps with placements
shifted by a pair with negative intercept, the increase in pressure
is the number of rows times the Bose integral of the associated
hinge.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K Y I : Type} [CommRing R] [Field K]

@[expose] public noncomputable section

/-- A complete tap family includes the coordinate forms at
their row pairs. -/
def Full (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : Prop :=
  ∀ y, ∃ i, a i = r y ∧ A i = coord y

/-- Duplicate placements with the second copy translated by `d`. -/
def extrude (a : I → Pair) (d : Pair) : I ⊕ I → Pair :=
  Sum.elim a (fun i => a i + d)
lemma Regular.duplicate {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Regular r a A) {d : Pair} (hd : d.b < 0) :
    Regular r (extrude a d) (Sum.elim A A) := by
  rintro (i | i) y hy
  · exact h i y hy
  · exact .inr ((add_lt_of_neg_right (a i).b hd).trans_le (h i y hy).le)

lemma Full.duplicate {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Full r a A) (d : Pair) : Full r (extrude a d) (Sum.elim A A) := by
  intro y
  obtain ⟨i,e,g⟩ := h y
  exact ⟨.inl i,e,g⟩

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
