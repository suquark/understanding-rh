-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Certificates.Detection.RationalWidthMove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Move a finite tensor between rational sites. Only the support of a
single presentation is inspected, even when its ambient index set is infinite. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]

namespace Price
variable {G : Filter (Unified.Row K)} (h : Price G)
include h

theorem res {x y : Obj K Plane} (hx : gridColumn x) (hy : gridColumn y) (le : x.Res y) :
    ∀ᶠ u in G, u.H y ≤ u.H x := by
  obtain ⟨c,rfl⟩ := repr h.w hx
  obtain ⟨d,rfl⟩ := repr h.w hy
  obtain ⟨a,ha⟩ := (RationalRead.RawRestrict.wins_iff h.w c d).mp le
  have e : (Request.res c d a).emit = some (.le (.var d) (.var c)) := by
    rw [Request.res,Request.emit,ite_eq_left ha]
  filter_upwards [h.ask _ e] with u hu
  exact sub_nonpos.mp ((Test.le_ok ..).mp hu)

theorem mul {x y : Obj K Plane} (hx : gridColumn x) (hy : gridColumn y)
    (a : x ≠ 0) (b : y ≠ 0) :
    ∀ᶠ u in G, u.H (x*y) = u.H x + u.H y := by
  obtain ⟨c,rfl⟩ := repr h.w hx
  obtain ⟨d,rfl⟩ := repr h.w hy
  have e : (Request.mul c d).emit = some
      (.eq (.var (RationalRead.gridProduct c d)) (.plus (.var c) (.var d))) := by
    simp only [Request.mul,Request.emit,(RationalRead.RawMove.live_iff h.w c).mpr a,
      (RationalRead.RawMove.live_iff h.w d).mpr b,Bool.and_self,ite_true]
  filter_upwards [h.ask _ e] with u hu
  simpa only [Test.eq_ok,Lin.eval,Function.comp_apply,RationalRead.RawMove.product_eq,
    abs_nonpos_iff,sub_eq_zero] using hu

theorem move {A : Type} (x : Obj K A) (f g : ℕ → A → Plane)
    (hf : ∀ n i, fixed (f n i)) (hg : ∀ n i, fixed (g n i))
    (lim : ∀ i, Tendsto (fun n => dist (f n i) (g n i)) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ᶠ u in G, u.H (Obj.map (f n) x) ≤ u.H (Obj.map (g n) x) + δ := by
  by_cases nz : x = 0
  · simp [nz,hd.le]
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨q,fee,l⟩ := motion r.lay f g lim (half_pos hd)
  let d := r.lay.finite_supp.toFinset.card
  let ε := δ/2 / ((d:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have room : (d:ℝ) * ε ≤ δ/2 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) he.le).trans ?_
    exact (mul_div_cancel₀ _ (by positivity : (d:ℝ)+1 ≠ 0)).le
  filter_upwards [l] with n hn
  have lines (i) (hi : i ∈ r.lay.supp) : ∀ᶠ u in G,
      u.H (Raw.edge K (f n i) (g n i) (r.lay.Leg i)).obj ≤
      (q:ℝ) * log (Nat.card (r.lay.Leg i)) + ε := by
    let cost := log (Nat.card (r.lay.Leg i))
    filter_upwards [h.fixed_wire _ _ (hf n i) (hg n i) (r.lay.Leg i) (accuracy cost ε)] with u e
    have hu := sub_le_iff_le_add'.mp ((abs_le.mp e).2.trans (accuracy_ok he))
    exact hu.trans (add_le_add (mul_le_mul_of_nonneg_right (hn i hi) (log_card_nonneg _)) le_rfl)
  filter_upwards [move_by_edges Unified.Row.H snap h.res h.mul r.lay r.val (Raw.obj_ne.mp nz)
    (f n) (g n) (hf n) (hg n) q ε lines] with u hu
  rw [← Raw.map_obj,← Raw.map_obj]
  exact hu.trans (add_le_add le_rfl ((add_le_add fee room).trans_eq (add_halves δ)))

end Price

end ExactPrice.RationalOnly
end
