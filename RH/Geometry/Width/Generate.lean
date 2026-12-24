module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Width.Base

/-! # Computing with generators

Realize lattice and Minkowski operations via finite sets of sites.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise Classical

lemma hull_union (s t : Finset Plane) : hull (s ∪ t) = hull s ⊔ hull t := by
  simp only [hull_eq_sup, Finset.sup_union]

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
