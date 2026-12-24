-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.Demand.DemandConvex

/-! A finite proof that a label is determined at a site gives an
    arbitrarily cheap insertion on the actual table. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Direct
open Kit
variable {K : Type} [Field K] {G : Filter (Obj K Plane → ℝ)} (rows : Width.Reading G)
include rows

variable {E X : Type} [Finite E]

theorem held {V : View Plane E} {x : E → X} {s : Plane}
    (h : V.Holds s x) (W : View Plane E) (sub : V ≤ W)
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p in G, seat p (W ⊔ View.copy s x) ≤ seat p W + δ := by
  induction h generalizing W δ with
  | actual hx =>
    rw [sup_eq_left.mpr (hx.copy_le.trans sub)]
    exact .of_forall fun _ => le_add_of_nonneg_right pos.le
  | @combine s _ _ _ x y z _ _ h i j =>
    have le : W ⊔ View.copy s z ≤ W ⊔ View.copy s x ⊔ View.copy s y :=
      fun _ _ _ ⟨⟨hw,hx⟩,hy⟩ => ⟨hw,fun e => h _ _ (hx e) (hy e)⟩
    filter_upwards [seat_mono rows le,i W sub (half_pos pos),
      j _ (sub.trans (le_sup_left (b:=View.copy s x))) (half_pos pos)] with p low u v
    linarith only [low,u,v]
  | @segment s t _ x _ _ a b ha hb hab i j =>
    filter_upwards [split rows W x s t ha hb hab (half_pos pos),
      i W sub (half_pos pos),j W sub (half_pos pos)] with p chord l r
    have e := add_le_add (mul_le_mul_of_nonneg_left l ha) (mul_le_mul_of_nonneg_left r hb)
    rw [← add_mul,hab,one_mul] at e
    linarith only [e,chord]

theorem holdings (V : View Plane E) (x : E → X) (s : Finset Plane)
    (h : V.HoldsOn s x) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p in G, seat p (V ⊔ View.copies s x) ≤ seat p V + δ := by
  induction s using Finset.induction_on generalizing δ with
  | empty =>
    rw [View.copies_empty,sup_bot_eq]
    exact .of_forall fun _ => le_add_of_nonneg_right pos.le
  | @insert i s _ ih =>
    have first : V.HoldsOn s x := fun u hu => h u (Finset.mem_insert_of_mem hu)
    have last := h i (Finset.mem_insert_self ..)
    have eq : V ⊔ View.copies (insert i s) x =
        V ⊔ View.copies s x ⊔ View.copy i x := by
      rw [← Finset.singleton_union,View.copies_union,View.copies_singleton,sup_comm (View.copy i x),sup_assoc]
    rw [eq]
    filter_upwards [ih first (half_pos pos),
      held rows last (V ⊔ View.copies s x) le_sup_left (half_pos pos)] with p l r
    linarith only [l,r]

end Certified.Watch.Direct
end
