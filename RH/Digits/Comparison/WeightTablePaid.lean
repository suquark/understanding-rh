import RH.Digits.Tables.WeightTableHistory
import RH.Digits.Tables.WeightTableOutputs
import RH.Digits.Comparison.WeightTableTotal

/-! Price the actual weighted pair from its input observations. Every
row history supplies both terminal heights. Appending the terminal
choices preserves that same history on both sides of the comparison. -/

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Certified Certified.Watch
open scoped Classical
namespace UniformDigits.Weight.Table
open BinaryInitial
open BinaryCompute (Params Slot Start degree)

variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K]
  {p : Ω → Obj K Plane → ℝ} {J : Ice G (ZMod 2)}

theorem pair (v : Params) (sign : Bool) (k : Slot v) (table : Direct.Table (G.map p)) :
    Extends p J (starts v sign k)
      (records (geo v sign k) (Pair.input v) (Pair.fan v)) (BinaryBalance.pairError v) := by
  let _ : Nonempty (History v (degree v)) := ⟨zeros v (degree v)⟩
  let _ : Nonempty (Pair.Finals v) := ⟨Pair.emptyFinals v⟩
  have bound (a : ℕ) (i : State v (degree v)) : |Pair.X v a i| ≤ (Pair.T v a : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (Budget.value_bound v (Pair.original v i)
      i.1.2.2.isLt (stage_picks v (degree v) i) a)
  let Q := (outputs (geo v sign k) (Pair.input v) (Pair.fan v)).comap
    (Equiv.prodAssoc (Start v) (History v (degree v)) (Pair.Finals v))
  have out : Extends p J (stages v sign k (degree v)) Q
      (outputError v) := outs v sign k table bound
  have eq : records (geo v sign k) (Pair.input v) (Pair.fan v) =
      BinaryInitial.chain (stages v sign k (degree v)) Q := rfl
  rw [eq]
  intro U _ _ n π V W b z f e hv paid
  exact (Extends.chain (D:=(History v (degree v))) (E:=Pair.Finals v)
    (steps v sign k table (degree v) le_rfl) table out π hv paid).mono_err
      (add_le_add le_rfl (pair_total v))

end UniformDigits.Weight.Table
