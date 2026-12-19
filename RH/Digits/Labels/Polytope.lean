module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Labels.Certificates
public import RH.Geometry.Width.Cell

/-!
# Copies on a polytope give free knowledge
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {E : Type} {V : View Plane E} {q : ℕ} {G : Type} {x : E → G}

/-- The polytope of available copies gives a profile for free reading. -/
theorem HoldsOn.knows {U : Cell} (hx : V.center.HoldsOn U x) :
    V.Knows q x U.support := by
  refine .of_holds U.vertices (fun _ ha => hx _ (U.vertices_subset ha)) fun P => .inr ?_
  rw [U.support_eq]
  exact (Finset.le_sup'_iff _).mp le_rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
