import RH.Geometry.Reflection.Twist.TwistControlled
import RH.Geometry.Reflection.Lanes.LaneTest

/-!
# Use the rows obtained by contracting at one site

The restriction fixes a matrix before one chooses any price to evaluate it.
Pair its original rows at both ends of a wire. Since there is no extra
column, floor(b/a)+1 copies suffice to transmit 2*2^b coordinates.
-/

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis TensorRate Reflection.Mirror Twist
open scoped Classical
noncomputable section
namespace AffineRows
abbrev route (K : Type) [Field K] (S : Finset Plane) :=
  Obj.map (page1 S) (Raw.edge K tip 0 (Fin 2)).obj *
    Obj.map (page2 S) (Raw.edge K 0 tip (Fin 2)).obj

abbrev Word (n : ℕ) := Fin n → Fin 2
variable {K : Type} [Field K] [Fintype K] {S : Finset Plane} [Nonempty ↥S]
    {a : ℕ} {r : ℝ}

/-- Generate only differences of the rank-one matrices actually requested. -/
def shifts {K : Type} [Field K] {j b : ℕ} (v : Word j → Word b → K) :
    AddSubgroup (Word b → Word b → K) :=
  AddSubgroup.closure (Set.range (fun i => (fun x y => v i x * v i y) - (fun x y => v 0 x * v 0 y)))

def sampleLength {K : Type} [Field K] {j b : ℕ} (v : Word j → Word b → K) (d : ℕ) :=
  Nat.card ↥(shifts v) * d

end AffineRows
