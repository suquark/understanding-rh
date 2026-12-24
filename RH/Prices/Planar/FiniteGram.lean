module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Grid.Triangle
public import RH.Tensor.Edges.Defs

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor WireGeometry CatLocal.Approx
open Filter Set
open scoped Classical
noncomputable section

namespace FiniteRoutes

def Wide (D : Distance V) (g : ℝ) : Prop :=
  let a := D (0,0) (1,0)
  let b := D (0,0) (0,1)
  let c := D (1,0) (0,1)
  a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ c+g ≤ a+b ∧ a+g ≤ b+c ∧ b+g ≤ a+c

/-- The quadratic form determined by the three squared side lengths. -/
def gram (D : Distance V) (x y : V) : ℝ :=
  let a := D (0,0) (1,0)
  let b := D (0,0) (0,1)
  let c := D (1,0) (0,1)
  (x.1-y.1)^2 * a^2 + (x.2-y.2)^2 * b^2 +
    (x.1-y.1)*(x.2-y.2)*(a^2+b^2-c^2)

end FiniteRoutes
end
