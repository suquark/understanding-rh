module
public import RH.Bounds.Demand.DemandSeats
public import RH.Digits.Recovery.Splitting.Binary
import all RH.Digits.Recovery.Splitting.Binary
import RH.Digits.Labels.CenteredPrice
import RH.Digits.Labels.Holds
import RH.Digits.Labels.Cell
import RH.Geometry.Width.Width

/-! The ordinary cost of a binary split is paid by two operations.
    First copy a fresh group label on A. Reveal the difference on B,
    using its old holdings on U. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Direct
open Kit
variable {K : Type} [Field K] {G : Filter (Obj K Plane → ℝ)} (rows : Table G)
include rows

open Fan Birth NumberField
variable {F E : Type} [Field F] [Finite E] [Nonempty E]
  {Q h : ℝ} (P : Pad F Q h) (x : E → 𝓞 F) (A B : Finset Plane)

def splitView : View Plane (E × P.G) :=
  View.copies A Prod.snd ⊔ View.copies B (fun z => x z.1 - P.rep z.2)

lemma split_upper (V : View Plane E) (U : Cell) (ha : U ≤ Cell.hull A)
    (hx : V.center.HoldsOn U x) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p in G, valueAt p (V.comap Prod.fst ⊔ splitView P x A B) - valueAt p V ≤
      (Cell.hull A).width * log (Nat.card P.G) + ((U ⊔ Cell.hull B).width - U.width) *
        log (Nat.card (Set.range fun z : E × P.G => x z.1 - P.rep z.2)) + δ := by
  let W := V.prod (View.copies A (id : P.G → P.G))
  have hg : W.center.HoldsOn (Cell.hull A) Prod.snd :=
    View.holdsOn_hull_iff.mpr (fun _ h => View.Holds.actual fun _ _ hz => hz.1.2 h)
  have hx' : W.center.HoldsOn U (fun z => x z.1) :=
    hx.pull_center (le_sup_left.trans W.le_center)
  let y (z : E × P.G) := x z.1 - P.rep z.2
  have hy : W.center.HoldsOn U y := hx'.map₂ (hg.subset ha) (fun a g => a - P.rep g)
  have hr : W.center.HoldsOn U (Set.rangeFactorization y) :=
    hy.of_fiber (fun _ _ he => Subtype.ext he)
  have step : V.comap Prod.fst ⊔ splitView P x A B ≤ W ⊔ View.copies B (Set.rangeFactorization y) := by
    rw [splitView,←sup_assoc]
    exact sup_le_sup le_rfl fun _ _ _ hz hb => congrArg Subtype.val (hz hb)
  filter_upwards [prod rows V (View.copies A (id : P.G → P.G)),
    copies_width rows P.G A (half_pos pos),reveal_cell rows W _ U B hr (half_pos pos),
    mono rows step] with p join fresh reveal forget
  change valueAt p W = _ at join
  change _ ≤ _ + _ * log (Nat.card (Set.range y)) + δ
  linarith only [join,(abs_le.mp fresh).2,reveal,forget]

lemma split_charge (V : View Plane E) (q : 10000 ≤ Q)
    (U : Cell) (hu : U ≤ Cell.hull A) (hx : V.center.HoldsOn U x)
    (fit : ∀ e g, x e - P.rep g ∈ P.box)
    (cost : (U ⊔ Cell.hull B).width - U.width ≤ 8 * Q ^ 210)
    (defect : (Cell.hull A).width + (U ⊔ Cell.hull B).width - U.width -
      (Cell.hull (A ∪ B)).width ≤ 18 / Q ^ 190)
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p in G, valueAt p (V.comap Prod.fst ⊔ splitView P x A B) - valueAt p V ≤
      (Cell.hull (A ∪ B)).width * log (Nat.card P.G) + 1/Q^160 + δ := by
  filter_upwards [split_upper rows P x A B V U hu hx pos] with p a
  exact a.trans (add_le_add (Fan.combine P q (Fan.log_attained P x fit) _ _ _ _
    (Cell.width_mono le_sup_left) cost defect) le_rfl)

end Certified.Watch.Direct
end
