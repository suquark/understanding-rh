module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Places.Family.JTransform
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology Real Function
open Certified.Kit.LocalSheet
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Layout (atom)
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {X : I → Plane}
namespace Family
variable (r : Family G v X)
variable {A Y R : Type} [Finite Y] [Finite R]

variable [Fintype I] [Nonempty I]

omit [Nonempty I] in
def support (X : I → Plane) : Finset Plane := Finset.univ.image X
omit [Nonempty I] in
def loss : ℝ := r.width (support X) * log 2 + 1

lemma support_ne (X : I → Plane) : (support X).Nonempty := Finset.univ_nonempty.image X

include r in
lemma loss_nn : 0 ≤ r.loss :=
  add_nonneg (mul_nonneg (r.laws.nn _ (support_ne X)) (log_nonneg (by norm_num))) zero_le_one

lemma sum_hit (L : Layout I Y) (t : Bool → Y → K) (nz : (∑ j, t j) ≠ 0) :
    ∀ᶠ w in G, ∃ j, t j ≠ 0 ∧
      r.money L (∑ j, t j) w ≤ r.money L (t j) w + r.loss := by
  have cover : (L.map X).supp ⊆ support X := by
    rw [Layout.supp_map]
    rintro _ ⟨i,_,rfl⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have e := r.exact.binary _ _ (t true) (t false) (support_ne X) cover
    (r.laws.nn _ (support_ne X)) zero_lt_one
  rw [← Fintype.sum_bool] at e
  filter_upwards [e] with w h
  rw [r.cost _ _ nz] at h
  have hit : ∃ j, (r.money L (∑ j, t j) w:WithBot ℝ) ≤
      read (r.val w) (L.map X) (t j) + ↑(r.loss) := by
    rcases le_total (read (r.val w) (L.map X) (t true)) (read (r.val w) (L.map X) (t false))
      with f|f
    · rw [max_eq_right f] at h
      exact ⟨false,h⟩
    rw [max_eq_left f] at h
    exact ⟨true,h⟩
  obtain ⟨j,hj⟩ := hit
  have hn : t j ≠ 0 := fun eq => by simp [eq] at hj
  rw [r.cost _ _ hn,← WithBot.coe_add,WithBot.coe_le_coe] at hj
  exact ⟨j,hn,hj⟩

end Family
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
