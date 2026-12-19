module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Grid.Accuracy
import Mathlib.Tactic.FieldSimp
public import RH.Tensor.Cost.Labels
public import RH.Geometry.Grid.Plane

/-! Use the squared distance as an exact rational input to the trial. -/
@[expose] public section
namespace GridApprox

variable {I : Type} [Fintype I]
def gram (u : I → Site) (i j : I) : ℚ := ∑ k : Fin 2, (u i k - u j k)^2

omit [Fintype I] in
lemma gram_eq (u : I → Site) (i j : I) :
    (gram u i j : ℝ) = dist (position (u i)) (position (u j))^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [gram,position,Real.dist_eq,sq_abs]

end GridApprox
