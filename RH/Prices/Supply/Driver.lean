module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Station.PaidSeed
public import RH.Prices.Supply.Supply
public import RH.Prices.Supply.Registered
public import RH.Prices.Derivation.Joint
public import RH.Prices.Rules.TensorHeight
public import RH.Prices.Height.Inputs

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open scoped Classical
namespace Certified.Derivation
variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem initial [CharZero K] : (ShortFit.allowedKit K).Seed :=
  Kit.seed_one inputD_pos inputFailures

end Certified.Derivation
