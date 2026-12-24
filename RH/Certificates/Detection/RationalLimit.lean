-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Detection.RationalView
import Mathlib.Tactic.Linarith

/-! Each original geometric request is met to any prescribed accuracy.
At fixed mesh size the number of rational requests is finite. -/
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

theorem all_rules {t : Test (Obj K Plane)} (a : Recipe t) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ᶠ u in G, t.holds δ (u.H ∘ Obj.map (site n)) := by
  cases a with
  | @restrict x y b =>
    apply Eventually.of_forall
    intro n
    filter_upwards [h.res (grid_map _ (grid_site n) x) (grid_map _ (grid_site n) y)
       (b.map (site n))] with u hu
    exact (Test.le_ok ..).mpr ((sub_nonpos.mpr hu).trans hd.le)
  | @multiply x y c d =>
    apply Eventually.of_forall
    intro n
    filter_upwards [h.mul (grid_map _ (grid_site n) x) (grid_map _ (grid_site n) y)
      ((Obj.map_eq_zero _ _).not.mpr c) ((Obj.map_eq_zero _ _).not.mpr d)] with u hu
    simpa only [Test.eq_ok,Lin.eval,Function.comp_apply,map_mul,hu,sub_self,abs_zero] using hd.le
  | linear x f g ha hb hs =>
    filter_upwards [h.blend x f g ha hb hs hd] with n hn
    filter_upwards [hn] with u hu
    exact (Test.le_ok ..).mpr (sub_le_iff_le_add'.mpr hu)
  | wire a b A _ _ l k =>
    filter_upwards [h.wire a b A hd] with n hn
    filter_upwards [hn] with u hu
    simp only [Test.holds,Test.le_ok,Lin.eval,Lin.eval_log,Function.comp_apply]
    have c := log_card_nonneg (Nat.card A)
    rw [abs_le] at hu
    exact ⟨by linarith only [hu.1,mul_le_mul_of_nonneg_right l c],
           by linarith only [hu.2,mul_le_mul_of_nonneg_right k c]⟩
  | binary L T U nz => exact h.binary L T U nz hd

end Price

end ExactPrice.RationalOnly
end
