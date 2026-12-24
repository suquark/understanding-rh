import RH.Digits.Tables.WeightTableThree
import RH.Digits.Holdings.WeightTableView
import RH.Digits.Comparison.WeightHalfPaid

/-! The two labels for xy and one label for the lower cut
are independent conditional on the row history. Both views are pulled
back to that same history, using the same centre. -/

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Certified Certified.Watch
open scoped Classical
namespace UniformDigits.Weight.Table
open BinaryInitial
open BinaryCompute (Params Slot Start degree)
open BinaryChoice (normal lo hi normal_ne layout)

variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K]
  {p : Ω → Obj K Plane → ℝ} {J : Ice G (ZMod 2)}

abbrev outputError (v : Params) : ℝ := baseFee v * 2 + 1 / (v.Qrow:ℝ) / 4

theorem outs (v : Params) (sign : Bool) (k : Slot v) (table : Direct.Table (G.map p))
    (bound : ∀ a (i : State v (degree v)), |Pair.X v a i| ≤ (Pair.T v a : ℤ)) :
    let g := geo v sign k
    let V := g.inputs (Pair.original v) ⊔ rows g (Pair.original v)
    Extends p J V ((outputs g (Pair.input v) (Pair.fan v)).comap
      (Equiv.prodAssoc (Start v) (History v (degree v)) (Pair.Finals v))) (outputError v) := by
  intro g V
  let D := Triple.Choice (Pair.T v 0) (Pair.L v 0)
  let E := Fin (2 * Pair.T v 1 * Pair.L v 1)
  let _ : Nonempty D := ⟨(Pair.emptyFinals v).1⟩
  let _ : Nonempty E := ⟨(Pair.emptyFinals v).2⟩
  let R := baseView v (BinaryChoice.Order.move g.forward (normal (lo g.fan)))
    (BinaryChoice.Order.move g.forward (normal (hi g.fan))) (Pair.X v 0)
  let Q := BinaryPaid.splitView ∅ (g.down 1 (lo g.fan)) (g.up 1 (lo g.fan)) (Pair.X v 1)
    (2 * Pair.T v 1 * Pair.L v 1)
  have main : Extends p J V R (baseFee v * 2) :=
    base_out v table _ _ (BinaryChoice.Order.move_ne g.forward (normal_ne _))
      (BinaryChoice.Order.move_ne g.forward (normal_ne _)) _ (bound 0)
  have last : Extends p J V Q (1 / (v.Qrow:ℝ) / 4) :=
    Half.paid v g rfl (Pair.original v) table (bound 1)
  have eq : (outputs g (Pair.input v) (Pair.fan v)).comap
      (Equiv.prodAssoc (Start v) (History v (degree v)) (Pair.Finals v)) =
      R.comap (fun i : State v (degree v) × D × E => (i.1,i.2.1)) ⊔
      Q.comap (fun i => (i.1,i.2.2)) := rfl
  rw [eq]
  intro L _ _ n π V₁ V₂ b z f e h₁ paid
  exact Extends.together (D:=D) (E:=E) main table last π h₁ paid

end UniformDigits.Weight.Table
