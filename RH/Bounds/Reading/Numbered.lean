module
public import RH.Prices.Derivation.Joint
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
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open Filter Topology Set OneTarget
open scoped Classical
namespace Certified.Watch
open Kit
variable {K : Type} [Field K] {B : Kit K} {m : ℕ} {S : Type}

abbrev Entry (K : Type) [Field K] := Obj K Plane

end Certified.Watch
