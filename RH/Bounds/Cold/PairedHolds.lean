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
omit [Nonempty E] in
private lemma center_sup_eq {ι : Type*} (t : Finset ι) (U : ι → View Plane E)
    (h : ∀ i ∈ t, ∀ W : View Plane E, V ≤ W →
      ∀ᶠ u in G, J.center (W ⊔ U i) u = J.center W u) :
    ∀ᶠ u in G, J.center (V ⊔ t.sup U) u = J.center V u := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t _ ih =>
    rw [Finset.sup_insert, sup_comm (U i), ← sup_assoc]
    filter_upwards [h i (Finset.mem_insert_self ..) _ le_sup_left,
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))] with u x y
    exact x.trans y

lemma center_sup_copies {s : Finset Plane} {x : E → X} (h : V.center.HoldsOn s x) :
    ∀ᶠ u in G, J.center (V ⊔ View.copies s x) u = J.center V u := by
  let W := V ⊔ View.copies s x
  refine ((J.center_mono (show V ≤ W from le_sup_left)).and ?_).mono
    fun _ q => le_antisymm q.2 q.1
  simp only [J.fixed_center]
  apply J.closed.le (f:=.var (Live.of W.center.layout _ (center_live W)))
    (g:=.var (Live.of V.center.layout _ (center_live V)))
  intro δ hd
  filter_upwards [eventually_map.mp (Direct.holdings J.table V.center x s h hd)] with u e
  rw [← View.center_sup_left] at e
  change Direct.valueAt (J.score u) W ≤ Direct.valueAt (J.score u) V + _ at e
  rw [J.score_center,J.score_center,J.fixed_center,J.fixed_center] at e
  exact e

lemma center_sup_join_copies {ι : Type*} [Finite ι] {Y : ι → Type}
    (s : ι → Finset Plane) (x : ∀ i, E → Y i)
    (h : ∀ i, V.center.HoldsOn (s i) (x i)) :
    ∀ᶠ u in G, J.center (V ⊔ View.join fun i => View.copies (s i) (x i)) u = J.center V u := by
  cases nonempty_fintype ι
  rw [View.join_eq_sup]
  exact J.center_sup_eq _ _ fun i _ _ hw => J.center_sup_copies ((h i).mono (View.center_mono hw))

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
