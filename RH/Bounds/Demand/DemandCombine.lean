module
public import RH.Bounds.Demand.FiniteCosts
import Mathlib.Tactic.Linarith
public import RH.Bounds.PrimePowers.Readout.Join

/-! The same finite list must pay for each possible catalyst sector. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Costs
open Filter

theorem recover {Ω α β γ : Type*} {G : Filter Ω} {A : α → Ω → ℝ} {B : β → Ω → ℝ}
    {C : γ → Ω → ℝ} {y c d : ℝ}
    (joint : Costs G (fun q : α × β => fun u => A q.1 u + B q.2 u) C c)
    (rebate : Costs G (fun (_:Unit) _ => y) B d) :
    Costs G A C (c-y+d) := by
  classical
  intro a ε he
  obtain ⟨s,hs⟩ := rebate () _ (half_pos he)
  obtain ⟨t,ht⟩ := joint.finite (s.image (fun b => (a,b))) (half_pos he)
  refine ⟨t,?_⟩
  filter_upwards [hs,ht] with u h k
  obtain ⟨b,hb,bound⟩ := h
  obtain ⟨x,hx,le⟩ := k (a,b) (Finset.mem_image_of_mem _ hb)
  exact ⟨x,hx,by dsimp only at le; linarith only [le,bound]⟩

theorem union_cost {Ω : Type*} {S X : Type} {I : Type*} [Fintype I] {G : Filter Ω}
    {J : View S X → Type*}
    (f : ∀ V : View S X, J V → Ω → ℝ) (V : View S X) (u : I → View S X)
    (c : I → ℝ)
    (h : ∀ W ≥ V, ∀ i, Costs G (f (W ⊔ u i)) (f W) (c i)) :
    Costs G (f (V ⊔ View.join u)) (f V) (∑ i, c i) := by
  classical
  rw [View.join_eq_sup]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => rw [Finset.sup_empty,sup_bot_eq,Finset.sum_empty]; exact Costs.refl _ _
  | @insert i s hi ih =>
    rw [Finset.sup_insert,sup_comm (u i),← sup_assoc,Finset.sum_insert hi]
    exact (h _ le_sup_left i).trans ih

end OAI.NumberTheory.ExtendedRiemannHypothesis.Costs
end
