import RH.Digits.Rows.WeightCore
import RH.Digits.Holdings.WeightHolds
import RH.Digits.Holdings.BinaryChoiceView

/-! The second terminal cut uses the same input as the final row. -/
noncomputable section
namespace UniformDigits.Weight.Half
open BinaryChoice
open OneFan (Point Inside)
open OneLine (Scale)
open OneCompute (Input Fan)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell View plane_inner)
open scoped RealInnerProductSpace Classical

section Lines
variable {D : OneBox.Layout} (G : Geometry D)

def below (n : ℕ) := tips (G.row n) D.layout.Z (Order.move G.forward (BinaryChoice.line G.fan n))
def above (n : ℕ) := tips (G.row n) D.layout.Z (-Order.move G.forward (BinaryChoice.line G.fan n))

variable {I : Type} {q : ℤ} {H : PositiveRead.Rules Cell I q}
  (support : ∀ U p, H.support U p = U.support (vec p))
  {n : ℕ}

include support in
theorem held_below (hn : 0 < n) (hr : n ≤ D.r) :
    OneHold.Outside (Order.reads G.forward H) D.layout.Z (fun p => RowGrid.Below D n (G.fan.coord p))
      (Cell.hull (∅ ∪ below G n)) :=
  Order.outside G.forward support D.layout.Z_pos.le fun p hp =>
    Order.wall _ D.layout.Z_pos.le (G.row_ge n hn hr) (BinaryChoice.line_ne G.fan n)
      (fun _ h => Cell.mem_hull (Finset.mem_union_right _ h)) p
      (by rw [line_dot]; exact sub_nonpos.mpr (le_of_not_gt hp))

include support in
theorem held_above (hn : 0 < n) (hr : n ≤ D.r) :
    OneHold.Outside (Order.reads G.forward H) D.layout.Z (fun p => RowGrid.Above D n (G.fan.coord p))
      (Cell.hull (∅ ∪ above G n)) :=
  Order.outside G.forward support D.layout.Z_pos.le fun p hp =>
    Order.wall _ D.layout.Z_pos.le (G.row_ge n hn hr) (neg_ne_zero.mpr (BinaryChoice.line_ne G.fan n))
      (by rw [Order.move_neg]; exact fun _ h => Cell.mem_hull (Finset.mem_union_right _ h)) p
      (by rw [inner_neg_left,line_dot]; exact neg_nonpos.mpr (sub_nonneg.mpr (le_of_not_gt hp)))

end Lines

variable {I : Type} {V : View Plane I} (v : Program.Params)
  (G : Geometry (Scale.ofInput v).D) (w : I → Input) (t : I → Fan)

def halfView : View Plane I :=
  division ∅ (G.down 1 (lo G.fan)) (G.up 1 (lo G.fan))
    (fun i => Program.value v (w i) 1) (fun i => (OneCompute.picks (t i) 1).left)

end UniformDigits.Weight.Half
end
