module
public import RH.Prices.Interpolate.Geometry

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows

variable {K T : Type} [Field K] {F : Filter (Obj K (Fin 4) → ℝ)}
  {G : Filter (Obj K T → ℝ)} {i : Fin 4 → T} {D : ℕ}

def plus {X : Type*} (a b : Line X) : Line X := a.sub (.mul (-1) b)

/-- Suppose the sum of the diagonals exceeds the sum of two opposite
sides by g. Every path from one side to the other has length at least g/2. -/
theorem lower {d : Distance T} (metric : IsPseudo d) {a b c e u v : T} {g t s : ℝ}
    (gap : d a b + d c e + g ≤ d a c + d b e)
    (first : Between d a b u t) (second : Between d e c v s) :
    g / 2 ≤ d u v := by
  have a1 := metric.triangle a u c
  have a2 := metric.triangle u v c
  have b1 := metric.triangle b u e
  have b2 := metric.triangle u v e
  rw [metric.comm b u] at b1
  rw [metric.comm v e] at b2
  rw [metric.comm c e] at gap
  linarith only [gap,a1,a2,b1,b2,first.1,first.2,second.1,second.2]

end InsertRows
