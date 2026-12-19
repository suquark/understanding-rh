module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

/-! To bound one row on the left one may inspect a fixed finite list of
rows on the right. Their identities are fixed before the answer u. The
best row on that list can depend on u. No global supremum is needed. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
variable {Ω : Type*} {α : Type*} {β : Type*} {γ : Type*} {G : Filter Ω}
variable {A : α → Ω → ℝ} {B : β → Ω → ℝ} {C : γ → Ω → ℝ} {c d : ℝ}

def Costs (G : Filter Ω) (A : α → Ω → ℝ) (B : β → Ω → ℝ) (c : ℝ) : Prop :=
  ∀ (a : α) (ε : ℝ), 0 < ε → ∃ t : Finset β,
    ∀ᶠ u in G, ∃ b ∈ t, A a u ≤ B b u + c + ε

namespace Costs

theorem of_le (h : ∀ a, ∃ b, ∀ᶠ u in G, A a u ≤ B b u + c) :
    Costs G A B c := by
  intro a ε he
  obtain ⟨b,hb⟩ := h a
  refine ⟨{b}, ?_⟩
  filter_upwards [hb] with u hu
  exact ⟨b,Finset.mem_singleton_self b,hu.trans (le_add_of_nonneg_right he.le)⟩

theorem refl (G : Filter Ω) (A : α → Ω → ℝ) : Costs G A A 0 :=
  of_le (fun a => ⟨a, Eventually.of_forall (fun _ => by simp)⟩)

theorem mono (h : Costs G A B c) (hd : c ≤ d) : Costs G A B d := by
  intro a ε he
  obtain ⟨t,ht⟩ := h a ε he
  refine ⟨t,?_⟩
  filter_upwards [ht] with u hu
  obtain ⟨b,hb,le⟩ := hu
  exact ⟨b,hb,by linarith only [le,hd]⟩

theorem finite (h : Costs G A B c) (s : Finset α) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Finset β, ∀ᶠ u in G, ∀ a ∈ s, ∃ b ∈ t, A a u ≤ B b u + c + ε := by
  classical
  choose l hl using fun a : s => h a.val ε he
  refine ⟨Finset.univ.biUnion l,?_⟩
  filter_upwards [eventually_all.mpr hl] with u hu a ha
  obtain ⟨b,hb,le⟩ := hu ⟨a,ha⟩
  exact ⟨b,Finset.mem_biUnion.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,hb⟩,le⟩

theorem trans (h : Costs G A B c) (k : Costs G B C d) : Costs G A C (c + d) := by
  intro a ε he
  obtain ⟨s,hs⟩ := h a (ε/2) (half_pos he)
  obtain ⟨t,ht⟩ := k.finite s (half_pos he)
  refine ⟨t,?_⟩
  filter_upwards [hs,ht] with u hu hv
  obtain ⟨b,hb,left⟩ := hu
  obtain ⟨z,hz,right⟩ := hv b hb
  exact ⟨z,hz,by linarith only [left,right]⟩

end Costs

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
