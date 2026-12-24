import RH.Digits.Holdings.WeightTableView

/-! Assign one copy of the full weighted records to each branch, slot and lane.
The raw and enlarged views share those records and differ only at the seed. -/
noncomputable section
namespace UniformDigits.Weight.Table
open BinaryCompute (Params)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical
variable (v : Params) (n : ℕ)

def rawPairs : View Plane (Raw v n) :=
  View.join fun b => View.join fun k => View.join fun l =>
    (records (geo v b k) (Pair.input v) (Pair.fan v)).comap (chosen b k l)

def rawView : View Plane (Raw v n) :=
  (BinaryView.seed v n).comap Prod.fst ⊔ rawPairs v n

def rawMore : View Plane (Raw v n) :=
  (BinaryFanPaid.plus v n).comap Prod.fst ⊔ rawPairs v n

end UniformDigits.Weight.Table
