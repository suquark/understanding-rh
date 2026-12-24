-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.WireGrid.Data.WireNode
public import RH.Prices.Fractions.AffTests

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
namespace FiniteStock.WireGrid
variable {I B : Type}

def length (d : I → I → ℝ) (l : List (I × I)) : ℝ :=
  (l.map fun e => d e.1 e.2).sum

variable (K : Type) [Field K] (d : I → I → ℝ)

lemma net_map (f : I → B) (l : List (I × I)) :
    Obj.map f (net K l) = net K (l.map (Prod.map f f)) := by
  induction l with
  | nil => exact map_one _
  | cons e l ih =>
    simp only [net_cons, map_mul, ih, ← Raw.map_obj, Raw.map_edge, List.map_cons, Prod.map]

variable {K}

lemma net_price (A : Rows K I) (l : List (I × I)) :
    ∀ᶠ p in A.rows, p (net K l) = length (distTable p) l := by
  induction l with
  | nil => exact A.laws.one
  | cons e l ih =>
    filter_upwards [A.laws.mul (Raw.edge_ne K e.1 e.2 (Fin 2)) (net_ne K l), ih] with p m h
    exact m.trans (congrArg (_ + ·) h)

end FiniteStock.WireGrid
end
