module
public import RH.Bounds.Reading.Extension

/-!
# Comparisons on the rational grid
Only strict rational comparisons occur in the edge guards. A bound
for every raw grid table is computed by summing 1+|a|² over its sites.
-/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open Filter Topology Set OneTarget
open scoped Classical
namespace Certified.Watch
open Kit
variable {K : Type} [Field K] {B : Kit K}

abbrev GridObj (K : Type) [Field K] := Obj K Grid

def place (x : GridObj K) : Entry K := Obj.map Survey.site x
def sqDistQ (a b : Grid) : ℚ := ∑ j, (a j - b j)^2

lemma sqDistQ_eq (a b : Grid) :
    (sqDistQ a b : ℝ) = dist (Survey.site a) (Survey.site b)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
  unfold sqDistQ
  push_cast
  rfl

end Certified.Watch
