-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Certificates.Detection.RationalBlend
import Mathlib.Tactic.Linarith

/-! Both coefficients use the same layout after rounding. Even if some
sites coalesce, its entries and their sums keep the same indices. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]

variable {X : Type} [Finite X]

namespace Price
variable {G : Filter (Unified.Row K)} (h : Price G)
include h

theorem binary (L : Layout Plane X) (T U : X → K) (nz : T+U ≠ 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ᶠ u in G, (pairTest (ticket L (T+U)) (ticket L T) (ticket L U)
      (sharedBit K L.finite_supp.toFinset)).holds δ (u.H ∘ Obj.map (site n)) := by
  apply Eventually.of_forall
  intro n
  let M := L.map (site n)
  let s := L.finite_supp.toFinset
  let t := M.finite_supp.toFinset
  have pre (i : Plane) (hi : i ∈ M.supp) : ∃ j ∈ L.supp, site n j = i := by
    unfold M at hi
    rwa [Layout.supp_map] at hi
  have rat (a) (ha : a ∈ M.supp) : fixed a := by
    obtain ⟨i,_,rfl⟩ := pre a ha
    exact grid_site ..
  obtain ⟨D,ok,ag⟩ := RationalRead.RawWin.cover h.w M rat T U nz
  have cmd : (Request.sum D).emit = some (RationalRead.RawWin.win D) := by
    rw [Request.sum,Request.emit,ite_eq_left ok]
  -- A collision only removes copies of the same shared digit.
  have drop : (Obj.map (site n) (sharedBit K s)).Res (sharedBit K t) := by
    change (Obj.map _ (Raw.label K (Subtype.val : ↥s → Plane) (Fin 2)).obj).Res _
    rw [← Raw.map_obj,Raw.map_label]
    refine Raw.label_drop K ?_
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj,eq⟩ := pre i (M.finite_supp.mem_toFinset.mp i.property)
    exact ⟨⟨j,L.finite_supp.mem_toFinset.mpr hj⟩,eq⟩
  have fixedBit : gridColumn (sharedBit K t) := by
    have r : RationalSites t := rat_iff.mpr fun _ h => rat _ (M.finite_supp.mem_toFinset.mp h)
    apply on_grid r
    exact (Layout.supp_pi _).trans <| Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property)
  filter_upwards [h.ask _ cmd,h.res (grid_map _ (grid_site n) _) fixedBit drop] with u pass fee
  have yes := (ag 0 u.H).mp pass
  have row (P : X → K) : Obj.map (site n) (ticket L P) = ticket M P :=
    (Raw.map_obj (site n) (Raw.of L P)).symm
  simp only [pair_iff,Function.comp_apply,row] at yes ⊢
  exact yes.trans (add_le_add (add_le_add le_rfl fee) hd.le)

end Price

end ExactPrice.RationalOnly
end
