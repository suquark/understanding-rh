module
public import RH.Bounds.Demand.FiniteCosts
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! To combine bounds at several children, choose one common finite menu
on the right. Its largest value pays for each of the children, hence also
their average. The menu itself can be empty when the left has no rows. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
variable {Ω : Type*} {α : Type*} {β : Type*} {γ : Type*} {G : Filter Ω}
variable {A : α → Ω → ℝ} {B : β → Ω → ℝ} {C : γ → Ω → ℝ} {c d : ℝ}

namespace Costs
variable {I : Type*} [Fintype I] {J : I → Type*}
def mean (M : ℝ) (Y : ∀ p, J p → Ω → ℝ) (a : ∀ p, J p) (u : Ω) :=
  (∑ p, Y p (a p) u) / M

theorem mean_le {M : ℝ} (count : (Fintype.card I : ℝ) = M) (hm : 0 < M)
    {Y : ∀ p, J p → Ω → ℝ} {d : I → ℝ}
    (pay : ∀ p, Costs G (Y p) B (d p)) :
    Costs G (mean M Y) B ((∑ p, d p)/M) := by
  classical
  intro a ε he
  choose t ht using fun p => pay p (a p) ε he
  let s := Finset.univ.biUnion t
  refine ⟨s, ?_⟩
  filter_upwards [eventually_all.mpr ht] with u hu
  have hI : Nonempty I := Fintype.card_pos_iff.mp (by
    rw [←count] at hm
    exact_mod_cast hm)
  have mem (p : I) {x} (h : x ∈ t p) : x ∈ s :=
    Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,h⟩
  have ne : s.Nonempty := by
    obtain ⟨p⟩ := hI
    obtain ⟨b,hb,_⟩ := hu p
    exact ⟨b,mem p hb⟩
  obtain ⟨b,hb,top⟩ := Finset.exists_max_image s (fun a => B a u) ne
  have line (p : I) : Y p (a p) u ≤ B b u + d p + ε := by
    obtain ⟨x,hx,h⟩ := hu p
    exact h.trans (add_le_add_left (add_le_add_left (top x (mem p hx)) _) _)
  refine ⟨b,hb,?_⟩
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => line p)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,count] at all
  unfold mean
  rw [div_le_iff₀ hm]
  field_simp
  linarith only [all]

end Costs

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
