import RH.Finite.SumDepth
import RH.Geometry.Reflection.Lanes.GateAmount
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open Filter Topology Real
open scoped Classical
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

variable {s : Finset Plane} {X : Type} [Finite X]

lemma score_binary (hs : s.Nonempty) (L : Layout Plane X) (sub : L.supp ⊆ s)
    (a c : X → K) : ∀ᶠ u in G,
      J.score u (Raw.of L (a+c)).obj ≤
        max (J.score u (Raw.of L a).obj) (J.score u (Raw.of L c).obj) + Flat.width s := by
  have nn := FiniteMirror.SingleFlag.width_pos s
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
  filter_upwards [J.closed.binary _ _ _ _ (fun _ hd => J.exact.sum law hd)] with u hu
  rw [h a ha,h c hc,h _ ht,max_div_div_right logTwo.le,div_le_iff₀ logTwo,add_mul,
    div_mul_cancel₀ _ logTwo.ne']
  exact hu

/-- Some original entry pays for the sum, up to one width per level.
This also covers zero entries and intermediate cancellation. -/
lemma score_sum {I : Type} [Fintype I] [Nonempty I] (hs : s.Nonempty)
    (L : Layout Plane X) (sub : L.supp ⊆ s) (f : I → X → K) :
    ∀ᶠ u in G, ∃ i, J.score u (Raw.of L (∑ j, f j)).obj ≤
      J.score u (Raw.of L (f i)).obj + Nat.clog 2 (Fintype.card I) * Flat.width s := by
  let P (d : ℕ) (t : X → K) := ∀ᶠ u in G, ∃ i, J.score u (Raw.of L t).obj ≤
    J.score u (Raw.of L (f i)).obj + d * Flat.width s
  have step (d : ℕ) (a b) (x : P d a) (y : P d b) : P (d+1) (a+b) := by
    filter_upwards [J.score_binary hs L sub a b,x,y] with u add ⟨i,left⟩ ⟨j,right⟩
    simp only [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    rcases le_total (J.score u (Raw.of L a).obj) (J.score u (Raw.of L b).obj) with h | h
    · rw [max_eq_right h] at add
      exact ⟨j,add.trans (add_le_add right le_rfl)⟩
    rw [max_eq_left h] at add
    exact ⟨i,add.trans (add_le_add left le_rfl)⟩
  have pad : P 0 0 := by
    let i : I := Classical.ofNonempty
    filter_upwards [J.score_nn (Raw.of L (f i)).obj] with u h
    have he : (Raw.of L (0 : X → K)).obj = 0 := Raw.obj_zero.mpr rfl
    exact ⟨i,by simpa [he,J.score_zero] using h⟩
  refine OAI.NumberTheory.sum_depth P step f (Nat.le_pow_clog (by decide : 1 < 2) _) pad ?_
  exact fun i => Eventually.of_forall fun u => ⟨i,by simp⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
