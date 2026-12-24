import RH.Digits.Tables.WeightViewJoin
import RH.Digits.Comparison.WeightTablePaid

/-! Extend the two prices on the seed by the same weighted records.
The previous signed contribution is pulled back along the first projection. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter Certified Certified.Watch
open scoped Classical
namespace UniformDigits.Weight.Table
open BinaryCompute (Params Seed seedZero)
open BinaryInitial

variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K]
    {p : Ω → Obj K Plane → ℝ} {J : Ice G (ZMod 2)}

theorem raw {v : Params} {n : ℕ} {b : Seed v n → Fin n → ZMod 2} {z f e : ℝ}
    (prices : Direct.Table (G.map p))
    (paid : BinaryInitial.Paid p J (BinaryView.seed v n) (BinaryFanPaid.plus v n) b z f e) :
    BinaryInitial.Paid p J (rawView v n) (rawMore v n) (b ∘ Prod.fst) z f
      (e + BinaryBalance.branchError v n) := by
  let _ : Nonempty (Seed v n) := ⟨seedZero v n⟩
  exact Extends.apply (allPairs v n prices (fun sign k => pair v sign k prices)) paid

end UniformDigits.Weight.Table
