module
public import RH.Prices.Fractions.PlaneSeed
public import RH.Prices.Fractions.ScaleSubset
public import RH.Prices.Fractions.HeatMetric

/-! Every grid point uses the same finite family of tensor tests.
The lengths in the coefficient comparison are measured before the
Euclidean drawing is chosen. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open CatLocal.Approx
open scoped Classical
namespace InsertRows
variable {K I : Type} [Field K] {A : Rows K I} {o x z p q : I}

/-- A finite grid estimate for rows with proportional parallel segments. -/
theorem Uniform.on_grid (K : Type) [Field K] : Uniform.GridEstimate K := by
  intro G alive h
  have : G.NeBot := alive
  exact h.heat_gram h.subset_law

/-- The signed four-point test supplies a compatible row of prices
at the requested sites and accuracy. -/
theorem seed_one (K : Type) [Field K] [CharZero K] {D R : ℕ}
    (hD : 0 < D) (fail : Square.Failures D R) : (ShortFit.allowedKit K).Seed :=
  seed_from_grid K (Uniform.on_grid K) hD fail

end InsertRows
end
