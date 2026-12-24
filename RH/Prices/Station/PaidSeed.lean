module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Fractions.HeatSeed

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter GridApprox Book Schedule
open scoped Classical Pointwise
namespace Certified.Kit
variable {K : Type} [Field K] {D R : ℕ}

theorem seed_one [CharZero K] (hD : 0 < D)
    (fail : Square.Failures D R) : (ShortFit.allowedKit K).Seed := by
  exact InsertRows.seed_one K hD fail

end Certified.Kit
end
