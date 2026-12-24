-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Geometry.Reflection.Lanes.GateAmount
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open Filter Topology Real
open scoped Classical
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

variable {s : Finset Plane} {X : Type} [Finite X]

include J in
lemma flat_nn (s : Finset Plane) (hs : s.Nonempty) : 0 ≤ Flat.width s := by
  rw [← J.width_eq]
  exact J.laws.nn s hs

lemma score_binary (hs : s.Nonempty) (L : Layout Plane X) (sub : L.supp ⊆ s)
    (a c : X → K) : ∀ᶠ u in G,
      J.score u (Raw.of L (a+c)).obj ≤
        max (J.score u (Raw.of L a).obj) (J.score u (Raw.of L c).obj) + Flat.width s := by
  have nn := J.flat_nn s hs
  by_cases ha : a = 0
  · rw [ha,zero_add]
    exact Eventually.of_forall fun _ => (le_max_right ..).trans (le_add_of_nonneg_right nn)
  by_cases hc : c = 0
  · rw [hc,add_zero]
    exact Eventually.of_forall fun _ => (le_max_left ..).trans (le_add_of_nonneg_right nn)
  by_cases ht : a+c = 0
  · have h : (Raw.of L (a+c)).obj = 0 := Raw.obj_zero.mpr ht
    filter_upwards [J.score_nn (Raw.of L a).obj] with u hu
    rw [h,J.score_zero]
    exact add_nonneg (hu.trans (le_max_left ..)) nn
  have h (t : X → K) (z : t ≠ 0) (u : Ω) :
      J.score u (Raw.of L t).obj = J.val u (Live.of L t z) / log 2 := J.score_pos u (Raw.obj_ne.mpr z)
  have law : SumRow K Flat.width (Live.of L (a+c) ht) (Live.of L a ha) (Live.of L c hc)
      (Flat.width s * log 2) := .intro s hs L sub a c ha hc ht
  filter_upwards [J.closed.binary _ _ _ _ (fun _ hd => J.flat_local.sum law hd)] with u hu
  rw [h a ha,h c hc,h _ ht,max_div_div_right logTwo.le,div_le_iff₀ logTwo,add_mul,
    div_mul_cancel₀ _ logTwo.ne']
  exact hu

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
