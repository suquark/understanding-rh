import RH.Digits.Holdings.Tilted
import RH.Digits.Rows.WeightCore

/-! The two pieces of each cut on the original assignment set.
The program supplies exactly one cut per row, including the last one. -/
namespace UniformDigits.Weight
open OneFan (Point Left Right)
open OneHold (Plane Outside)
open OneLine (Scale)
open OneCompute (Input)
variable {I K : Type*}

/-- The two pieces of a single integer cut and their actual sites. -/
structure Chord {q : ℤ} {H : PositiveRead.Rules K I q}
    (g : Plane H) (Z z : ℝ) (x a : I → ℤ) where
  U : K
  V : K
  low : g.held U a
  high : g.held V (x - a)
  down : Outside H Z (fun p => z * p.1 < p.2) U
  up : Outside H Z (fun p => p.2 < z * p.1) V

structure Holdings {m : ℕ} {q : ℤ} {H : PositiveRead.Rules K I q}
    (g : Plane H) (s : Scale m q) (w : I → Input)
    (row : ℕ → I → ℤ × ℤ) (x b₁ b₂ z a : I → ℤ) where
  fan : s.D.layout.Fan
  Ux : K
  Uy : K
  left : g.held Ux (fun i => (w i).x)
  right : g.held Uy (fun i => (w i).y)
  label : g.held Ux (fun i => ((w i).A : ℤ))
  xoff : Outside H s.D.layout.Z (Left fan) Ux
  yoff : Outside H s.D.layout.Z (Right fan) Uy
  U : ℕ → K
  W : ℕ → K
  low : ∀ n, 0 < n → n ≤ s.r →
    g.held (U n) (fun i => (row n i).1)
  west : ∀ n, 0 < n → n < s.r →
    g.held (Tape.Geometry.W s g) (fun i => (row n i).1)
  high : ∀ n, 0 < n → n ≤ s.r →
    g.held (W n) (fun i => (row n i).2)
  below : ∀ n, 0 < n → n ≤ s.r → Outside H s.D.layout.Z
    (fun p => RowGrid.Below s.D n (fan.coord p)) (U n)
  above : ∀ n, 0 < n → n ≤ s.r → Outside H s.D.layout.Z
    (fun p => RowGrid.Above s.D n (fan.coord p)) (W n)
  lower : Chord g s.D.layout.H (BinaryChoice.lo fan) x b₁
  upper : Chord g s.D.layout.H (BinaryChoice.hi fan) x b₂
  final : Chord g s.D.layout.Z (BinaryChoice.lo fan) z a

abbrev Holds (v : Program.Params) {H : PositiveRead.Rules K I (v.q : ℤ)}
    (g : Plane H) (w : I → Input) (t : I → OneCompute.Fan) :=
  Holdings g (Scale.ofInput v) w
    (fun n i => Program.split v (w i) n)
    (fun i => (w i).x * (w i).y)
    (fun i => (OneCompute.picks (t i) 0).left) (fun i => (OneCompute.picks (t i) 0).root)
    (fun i => Program.value v (w i) 1) (fun i => (OneCompute.picks (t i) 1).left)

namespace Holds
open BinaryChoice (hi)
variable {v : Program.Params} {H : PositiveRead.Rules K I (v.q : ℤ)}
  {g : Plane H} {w : I → Input} {t : I → OneCompute.Fan} (u : Holds v g w t)
local notation "s₀" => Scale.ofInput v
local notation "r₀" => OnePolynomial.r v.m v.h

/-- The upper cut on the final input is already the last row. -/
def upperG : Chord g (s₀).D.layout.Z (hi u.fan) (fun i => Program.value v (w i) 1)
    (fun i => Program.firstEnd v (w i)) := by
  have hr : 0 < r₀ := v.m_pos.trans_le v.row_bounds.1
  have side p := Parallel.side u.fan (s₀).D.upperFrac p
  simp only [Parallel.top (s₀).D,one_mul] at side
  refine ⟨u.U r₀, u.W r₀, u.low r₀ hr le_rfl, ?_, ?_, ?_⟩
  · have hh := u.high r₀ hr le_rfl
    simp only [Program.split, Program.input, ite_true, OneCompute.cut] at hh
    exact hh
  · exact fun p h => u.below r₀ hr le_rfl p (not_lt.mpr ((side p).1.mpr (not_lt.mp h)))
  · exact fun p h => u.above r₀ hr le_rfl p (not_lt.mpr ((side p).2.mpr (not_lt.mp h)))

end Holds
end UniformDigits.Weight
