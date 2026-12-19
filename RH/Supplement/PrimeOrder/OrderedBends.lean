module
public import RH.Prices.Places.Slopes.PlainMain
public import RH.Bounds.Levels.LevelSource

/-! Each incoming rational branch is copied at every ordered mesh
position. Only the distinguished descending position is omitted. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels Gain
open High.History ExactPrice.FiniteSlopes ExactPrice.Temperatures
namespace ExactPrice.Offset

namespace Serial
open Enumerate SlopeStep

def branch (s : Branch) : Option s.B → ℚ
  | none => s.row
  | some j => s.side j

def bend (s : Branch) (book : Book) (n : ℕ) : Branch where
  A := s.A × Fin (n+2)
  B := {j : Option s.B × Fin (n+2) // j ≠ (none,0)}
  heads := s.heads.pair (Labels.fin (n+2))
  sides := exceptAt ((option s.sides).pair (Labels.fin (n+2))) (none,0)
  head j := s.head j.1 + rowSlope book j.2
  row := s.row + rowSlope (N:=n) book 0
  side j := branch s j.val.1 + rowSlope book j.val.2
  height := s.height

end Serial

/-- Only Sheet.raw reads this page. It ignores the original heights. -/
def expand {E : Type} (a : ExactPrice.FiniteSlopes.Sheet E) (book : Book) (N : a.J → ℕ) : ExactPrice.FiniteSlopes.Sheet E :=
  ⟨a.J,a.order,fun i => Serial.bend (a.arm i) book (N i),a.coefficient⟩

def expandAt {E : Type} (a : ExactPrice.FiniteSlopes.Sheet E)
    (book : Book) (N : ℕ) := expand a book (fun _ => N)

end ExactPrice.Offset
end
