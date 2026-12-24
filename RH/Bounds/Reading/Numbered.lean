-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Derivation.Global
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Order.Filter.Finite

/-!
# Numbered atomic rows suffice
A comparison uses a nonzero tensor and a finite list of nonzero
alternatives on the same Fin m. The list is read before the sites
are moved. Distinct alternatives may become equal after the move.
-/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology Set OneTarget
open scoped Classical
namespace Certified.Watch
open Kit
variable {K : Type} [Field K] {B : Kit K} {m : ℕ} {S : Type}

abbrev Entry (K : Type) [Field K] := Obj K Plane

end Certified.Watch
