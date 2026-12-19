module
public import RH.Prices.Places.Columns.OffsetFactors
public import RH.Prices.Places.Sensors.SectorLevel
public import RH.Prices.Places.Columns.OffsetRows

/-! The input is an alphabet, two ordered sets of variables, their
rational positions, and integer factors z-X or X. No point of the
real plane has to be constructed to read a coefficient. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis DigitLabels Graded
open Certified Certified.Watch
namespace SectorSchema
open LinearRow ExactPrice.Offset

structure Raw (L X I : Type) where
  data : Data L
  rows : Labels X
  taps : Labels I
  factor : L → I → Factor X
  row : X → ℚ
  tap : I → ℚ

namespace Raw
variable {L X I : Type} (a : Raw L X I)

def table (n : ℕ) (d : Deg X I) := inputs a.data a.rows a.taps n d

def coeff (l : L) (d : Deg X I) : ℤ :=
  entry a.rows (factors a.taps d.2 (a.factor l)) d.1

def entries (n : ℕ) (d : Deg X I) : Entry L n d → ℤ := coef a.coeff

def point {n : ℕ} : Inputs.Pos L X I n → Grid
  | (_, .inl c) => c.grid
  | (_, .inr (.inl x)) => ![a.row x,0]
  | (_, .inr (.inr i)) => ![a.tap i,0]

def grid (n : ℕ) (d : Deg X I) (i : Fin (a.table n d).size) : Grid :=
  a.point ((a.table n d).tags.get i)

def live (n : ℕ) (d : Deg X I) : Bool :=
  (a.table n d).labels.all.any fun x => decide (a.entries n d x ≠ 0)

def cell (n : ℕ) (d : Deg X I) : RawCode :=
  Columns.cell (a.table n d).labels (a.table n d).read (a.entries n d)

def level (B : ℕ) : List (Σ _ : ℕ, Deg X I) :=
  letI := a.rows.eq
  letI := a.taps.eq
  Scan.level a.rows.all a.taps.all a.rows.cover a.taps.cover B

theorem live_iff (n : ℕ) (d : Deg X I) : a.live n d = true ↔ a.entries n d ≠ 0 := by
  simp only [live,List.any_eq_true,decide_eq_true_eq,Function.ne_iff,Pi.zero_apply]
  exact ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,(a.table n d).labels.cover x,h⟩⟩

end Raw
end SectorSchema
end
