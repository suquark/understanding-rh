module
public import RH.Coefficients.Sectors.HeatGrid
public import RH.Geometry.Approximation.Pair

/-! A fixed finite list of displacements may contain repetitions. A subset
selects indices, so repetitions represent distinct available powers. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
open OAI.NumberTheory.Transcendence.Tensor Filter Graded.Word

variable {I J : Type} {Ω : Type*}

/-- Every left subset is supplied at its own position and at least its score. -/
def SubsetCover (a : I → Pair) (b : J → Pair) : Prop :=
  ∀ s : Finset I, ∃ r : Finset J,
    (∑ i ∈ s, a i).site = (∑ j ∈ r, b j).site ∧
    (∑ i ∈ s, a i).b ≤ (∑ j ∈ r, b j).b

/-- The tests may depend on the two lists and ε. The common answer u
is read only after all those tests have been specified. -/
def SubsetLaw (G : Filter Ω) (L : Ω → Plane → ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (a : I → Pair) (b : J → Pair),
    (∀ i, (a i).b < 0) → (∀ j, (b j).b < 0) → SubsetCover a b →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ u in G,
      (∑ i, wireValue (L u (a i).site) (a i).b) ≤
        (∑ j, wireValue (L u (b j).site) (b j).b) + ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
