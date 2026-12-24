module
public import RH.Prices.Places.Family.JDynamic
public import RH.Coefficients.Weights.FireVariable

/-! Use the integer coefficient model on the same changing rows.
No distance or width on the plane is supplied to the subset test. -/
@[expose] public noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis Filter
namespace InsertRows.Uniform.Regular

theorem subset_law {K : Type} [Field K] {G : Filter (Row K)} [G.NeBot]
    (h : Regular G) : BoseInsertion.SubsetLaw G length :=
  h.family.subset_law (trivAV_ultra K)

end InsertRows.Uniform.Regular
end
