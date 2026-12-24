module
public import RH.Geometry.Integration.HeatSquared
public import RH.Prices.Fractions.ScaleGram

/-! Weighted variance directly controls each requested displacement.
All lengths are read on the same row. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis BoseInsertion Filter

namespace InsertRows.Uniform.Regular
open FiniteRoutes
variable {K : Type} [Field K] {G : Filter (Row K)}

theorem heat_gram (h : Regular G) (law : SubsetLaw G length)
    (k : ℕ) (hk : 0 < k) (x y : ↥(grid k)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in G, |metric w x y ^ 2 - gram (metric w) x y| ≤ ε :=
  h.grid_gram (HeatGrid.square_upper law h.length_neg
      (fun x _ t => h.length_positive_scale x t) h.length_nonneg
      (fun z => ⟨_,h.length_upper z⟩))
    k hk x y ε he
end InsertRows.Uniform.Regular
end
