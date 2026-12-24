import RH.Digits.Parameters.OnePeriod
import RH.Digits.Comparison.WeightViewPaid
import RH.Digits.Comparison.BinaryFanPaid

/-!
Apply the single common length to the two successive fans. At each position the
weighted table uses the same seed and the same two residue totals.
-/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified PriceDescent.Window
open Filter Certified Certified.Watch
open scoped Classical

namespace UniformDigits.OnePeriod
open BinaryCompute (Params atPosition Index)
open BinaryFanPaid (budget)
variable {Ω : Type*} {G : Filter Ω}

theorem raw (v : Params) (j : Index v) {k : Type} [Field k]
    (p : Ω → Obj k Plane → ℝ) (J : Ice G (ZMod 2)) (rows : Direct.Table (G.map p)) :
    let d := atPosition v j
    let n := block v
    BinaryInitial.Paid p J (Weight.Table.rawView d n) (Weight.Table.rawMore d n) (fun i => i.1.b)
      (budget d n) (BinaryFanPaid.floor d n) (BinaryFanPaid.err d n + BinaryBalance.branchError d n) :=
  Weight.Table.raw (v:=atPosition v j) (n:=block v) (J:=J) (b:=fun i => i.b)
    (z:=budget _ _) (f:=BinaryFanPaid.floor _ _) (e:=BinaryFanPaid.err _ _) rows
    (BinaryFanPaid.pads rows (BinaryFanPaid.two rows
      (BinaryInitial.base_paid rows (block_ok v j J))))

end UniformDigits.OnePeriod
