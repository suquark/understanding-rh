import RH.Digits.Tables.WeightViewRaw
import RH.Digits.Splitting.BinaryPaidStep
import RH.Digits.Comparison.BinaryBalanceBudget

/-! Pull each single-pair estimate back along its seed observation. The
choices are independent in the order lane, slot, branch, while both prices
reuse the original observations of the two binary fans. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter Certified Certified.Watch
open scoped Classical
namespace UniformDigits.Weight.Table
open BinaryCompute (Params Start Slot Seed)
open BinaryInitial (Extends)
open BinaryView (seed)
open BinaryFanPaid (plus)

variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K]
    {p : Ω → Obj K Plane → ℝ} {J : Ice G (ZMod 2)}
    (v : Params) (n : ℕ)

private def single (b : Bool) (k : Slot v) (l : Fin n) :
    View Plane (Seed v n × Pair.D v) :=
  (records (geo v b k) (Pair.input v) (Pair.fan v)).comap
    (fun i => (i.1.start b k l, i.2))

private def byLane (b : Bool) (k : Slot v) :
    View Plane (Seed v n × (Fin n → Pair.D v)) :=
  View.join fun l => (single v n b k l).comap (fun i => (i.1,i.2 l))

private def side (b : Bool) :
    View Plane (Seed v n × (Slot v → Fin n → Pair.D v)) :=
  View.join fun k => (byLane v n b k).comap (fun i => (i.1,i.2 k))

theorem allPairs (prices : Direct.Table (G.map p))
    (h : ∀ (b : Bool) (k : Slot v), Extends p J
      ((geo v b k).inputs (initial v))
      (records (geo v b k) (Pair.input v) (Pair.fan v))
      (BinaryBalance.pairError v)) :
    Extends p J (seed v n) (rawPairs v n)
      (BinaryBalance.branchError v n) := by
  let : Nonempty (Pair.D v) := ⟨Pair.zero v⟩
  have one (b : Bool) (k : Slot v) (l : Fin n) :
      Extends p J (seed v n) (single v n b k l)
        (BinaryBalance.pairError v) :=
    Extends.pull (h b k) (fun i : Seed v n => i.start b k l) (BinaryFanPaid.inputs v n b k l)
  have lane (b : Bool) (k : Slot v) :
      Extends p J (seed v n) (byLane v n b k)
        (∑ _ : Fin n, BinaryBalance.pairError v) :=
    Extends.join (D := fun _ : Fin n => Pair.D v)
      prices (single v n b k) _ (one b k)
  have branch (b : Bool) :
      Extends p J (seed v n) (side v n b)
        (∑ _ : Slot v, ∑ _ : Fin n, BinaryBalance.pairError v) :=
    Extends.join (D := fun _ : Slot v => Fin n → Pair.D v)
      prices (byLane v n b) _ (lane b)
  have total : BinaryBalance.branchError v n =
      ∑ _ : Bool, ∑ _ : Slot v, ∑ _ : Fin n, BinaryBalance.pairError v := by
    simp only [Slot, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, BinaryBalance.branchError]
    push_cast
    ring
  rw [total]
  intro L _ _ m π V W b z f e hv paid
  exact Extends.join (D := fun _ : Bool => Slot v → Fin n → Pair.D v)
    prices (side v n) _ branch π hv paid

end UniformDigits.Weight.Table
