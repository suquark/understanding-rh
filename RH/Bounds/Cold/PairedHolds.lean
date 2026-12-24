-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Cold.PairedConvex
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (J : Ice G k)

variable [Nonempty E]
variable {V : View Plane E} {X : Type}
lemma center_sup_copies {s : Finset Plane} {x : E → X} (h : V.center.HoldsOn s x) :
    ∀ᶠ u in G, J.center (V ⊔ View.copies s x) u = J.center V u := by
  let W := V ⊔ View.copies s x
  refine ((J.center_mono (show V ≤ W from le_sup_left)).and ?_).mono
    fun _ q => le_antisymm q.2 q.1
  simp only [J.fixed_center]
  apply J.closed.le (f:=.var (Live.of W.center.layout _ (center_live W)))
    (g:=.var (Live.of V.center.layout _ (center_live V)))
  intro δ hd
  filter_upwards [eventually_map.mp (Direct.holdings J.width_reading V.center x s h hd)] with u e
  rw [← View.center_sup_left] at e
  change Direct.valueAt (J.score u) W ≤ Direct.valueAt (J.score u) V + _ at e
  rw [J.score_center,J.score_center,J.fixed_center,J.fixed_center] at e
  exact e

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
