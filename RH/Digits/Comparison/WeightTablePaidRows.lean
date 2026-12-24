import RH.Digits.Splitting.BinaryPaidStep
import RH.Digits.Arithmetic.WeightBound
import RH.Digits.Comparison.WeightTablePrice
import RH.Digits.Holdings.WeightTableView

/-! At stage j the assignment already includes the choices in the
preceding rows. Its center can evaluate every input of row j+1. The
choice in this row is independent of these inputs. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter Certified Certified.Watch
open scoped Classical
namespace UniformDigits.Weight.Table
open BinaryInitial
open BinaryCompute (Params Slot Start degree)
open BinaryPaid (splitView)
open Budget (T)

variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K]
  {p : Ω → Obj K Plane → ℝ} {J : Ice G (ZMod 2)}
  (v : Params) (sign : Bool) (k : Slot v)

abbrev starts := (geo v sign k).inputs (initial v)

def stages (j : ℕ) : View Plane (State v j) :=
  (geo v sign k).inputs (stageInput v j) ⊔
    View.join (fun i : Fin j => divideRow (geo v sign k) (stageInput v j) i)

abbrev entry (j : ℕ) := rowInput v (stageInput v j) j

def oneRow (j : ℕ) : View Plane (State v j × Choice v j) :=
  splitView (store v (j+1)) (Half.below (geo v sign k) (j+1))
    (Half.above (geo v sign k) (j+1)) (entry v j) _

def unitCost (v : Params) := 1/(v.Qrow:ℝ)/4

/-- Before any choice in row j+1 the original three inputs are held at W.
All earlier positive rows have their first pieces there. -/
theorem entry_west (price : Ice G (ZMod 2)) (j : ℕ) (hj : j < degree v) :
    (stages v sign k j).center.HoldsOn (Cell.hull (store v (j+1))) (entry v j) := by
  let V := stages v sign k j
  let L := geo v sign k
  let D := Cell.hull (store v (j+1))
  by_cases hn : j+1 < degree v
  swap
  · rw [store,ite_eq_right hn]
    exact BinaryChoice.at_origin _
  let R := BinaryChoice.Order.reads L.forward (BinaryRead.atBase price V (BinaryRead.two v))
  let g := BinaryChoice.Order.chart L.forward (BinaryRead.plane price v (show V ≤ V from le_rfl))
  let U := Tape.Geometry.W (OneLine.Scale.ofInput v) g
  have ew : D = U := by
    unfold D
    rw [store,ite_eq_left hn,Cell.hull_singleton]
    unfold U g Tape.Geometry.W
    rw [BinaryChoice.Order.chart_axis]
    rfl
  have sub (A : Cell) (h : ∀ p, R.support U p ≤ R.support A p) : D ≤ A := by
    rw [ew,← Cell.support_le_support]
    intro x
    have h' := h (BinaryChoice.Order.turn L.forward (x 0, x 1))
    simp only [R,BinaryChoice.Order.reads,BinaryChoice.Order.twice] at h'
    change U.support (BinaryRead.vec (x 0,x 1)) ≤ A.support (BinaryRead.vec (x 0,x 1)) at h'
    rwa [BinaryRead.vec_eta] at h'
  have sx : D ≤ Cell.hull L.X := sub _ (Tape.Geometry.left_cover
    (s:=OneLine.Scale.ofInput v) L.fan g (L.held_left (BinaryRead.support price V)))
  have sy : D ≤ Cell.hull L.Y := sub _ (Tape.Geometry.right_cover
    (s:=OneLine.Scale.ofInput v) L.fan g (L.held_right (BinaryRead.support price V)))
  have input : L.inputs (stageInput v j) ≤ V := le_sup_left
  have hx := (BinaryChoice.Geometry.x_le input).subset sx
  have hy := (BinaryChoice.Geometry.y_le input).subset sy
  have hA := (BinaryChoice.Geometry.label_le input).subset sx
  have known (b : Fin j) :
      V.center.HoldsOn D (fun i => (stageInput v j i).pick b) := by
    have h : b.val+1 < degree v := lt_of_le_of_lt b.isLt hj
    apply View.holdsOn_hull_iff.mpr
    intro p hp
    refine .actual fun i z he => (he.1.2 b).1 (Finset.mem_union_left _ ?_)
    change p ∈ store v (j+1) at hp
    rw [store, ite_eq_left h]
    rwa [store, ite_eq_left hn] at hp
  refine (((hx.pair hy).pair hA).pair (View.HoldsOn.pi known)).of_fiber ?_
  intro i z he
  obtain ⟨id,early⟩ := Prod.mk.inj he
  obtain ⟨bits,pad⟩ := Prod.mk.inj id
  obtain ⟨ix,iy⟩ := Prod.mk.inj bits
  exact Program.input_agree v ix iy (Int.ofNat_injective pad)
    (fun b hb => congrFun early ⟨b,hb⟩) hj

/-- One new integer is chosen in this row. Its input has the stated
height for every assignment of the previous rows. -/
theorem one (rows : Direct.Table (G.map p)) (j : ℕ) (hj : j < degree v) :
    Extends p J (stages v sign k j) (oneRow v sign k j) (unitCost v) := by
  let g := geo v sign k
  let S := store v (j+1)
  have old := entry_west v sign k J j hj
  intro U _ _ m π V W b z f e hv paid
  refine BinaryPaid.split (T := T v (j+1)) rows S (Half.below g (j+1)) (Half.above g (j+1))
    (entry v j) (range_pos v j) old ?_ ?_ π hv paid
  · intro i
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (Budget.input_height v (stageInput v j i) i.1.2.2.isLt
      (stage_picks v j i) (Nat.succ_pos _) hj)
  exact row_pay v S (BinaryChoice.Order.move_ne g.forward
    (BinaryChoice.line_ne g.fan (j+1))) (j+1) hj

end UniformDigits.Weight.Table
