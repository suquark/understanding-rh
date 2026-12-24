module
public import RH.Prices.WireGrid.First.ShiftCharge
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two links with a common start have cancelling first-order errors.
On the two matching radii, contraction saves exactly one diameter. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open scoped Classical
namespace FiniteStock.Shifts.Second
open WireTicket WireGrid

lemma scaled_dist (x y : Plane) {s : ℝ} (hs : 0 < s) :
    s * dist (s⁻¹ • x) y = ‖x - s • y‖ := by
  have eq : x - s • y = s • (s⁻¹ • x - y) := by rw [smul_sub,smul_inv_smul₀ hs.ne']
  rw [dist_eq_norm,eq,norm_smul,Real.norm_of_nonneg hs.le]

lemma two_links (y w : Plane) {s ε : ℝ} (hs : 0 < s) (hw : 0 < ‖w‖)
    (small : ‖y‖^2 ≤ s*‖w‖*ε) :
    s*dist (s⁻¹ • y) (-w) + s*dist (s⁻¹ • y) w ≤ s*dist (-w) w + ε := by
  rw [scaled_dist _ _ hs,scaled_dist _ _ hs,smul_neg,sub_neg_eq_add,across]
  have rad : ‖s • w‖ = s*‖w‖ := by rw [norm_smul,Real.norm_of_nonneg hs.le]
  have h : ‖y‖^2 ≤ ‖s • w‖*ε := rad.symm ▸ small
  rw [show s*(2*‖w‖) = 2*‖s • w‖ by rw [rad]; ring]
  apply le_of_mul_le_mul_left _ (show 0 < ‖s • w‖ by rw [rad]; exact mul_pos hs hw)
  linarith only [parallelogram_law_with_norm ℝ y (s • w),h,
    sq_nonneg (‖y+s • w‖-‖s • w‖),sq_nonneg (‖y-s • w‖-‖s • w‖)]

lemma same_link (w : Plane) {s : ℝ} (hs : 1 < s) :
    s*dist (s⁻¹ • w) w = (s-1)*‖w‖ := by
  rw [scaled_dist _ _ (one_pos.trans hs),show w - s • w = (1-s) • w by rw [sub_smul,one_smul], norm_smul,Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr hs),neg_sub]

variable {E J : Type} [Fintype E] [Fintype J]

lemma common_scale (y : J → Plane) (w : E → Plane) (b : ℕ) {ε : ℝ}
    (he : 0 < ε) (hw : ∀ e, 0 < ‖w e‖) :
    ∃ s : ℕ, b < s ∧ ∀ j e, ‖y j‖^2 ≤ (s:ℝ)*‖w e‖*ε := by
  let c (j : J) (e : E) := ‖y j‖^2 / (‖w e‖*ε)
  have nn (j : J) (e : E) : 0 ≤ c j e := div_nonneg (sq_nonneg _) (mul_pos (hw e) he).le
  let D := ∑ j, ∑ e, c j e
  let s := max b ⌊D⌋₊ + 1
  refine ⟨s, Nat.lt_succ_of_le (le_max_left _ _),fun j e => ?_⟩
  have bound : c j e ≤ D := (single_le_sum (f:=c j) (fun i _ => nn j i) (mem_univ e)).trans
    (single_le_sum (f:=fun h => ∑ i, c h i)
      (fun h _ => sum_nonneg fun i _ => nn h i) (mem_univ j))
  rw [mul_assoc]
  apply (div_le_iff₀ (mul_pos (hw e) he)).mp
  exact bound.trans ((Nat.lt_floor_add_one D).le.trans (by
    unfold s
    push_cast
    exact add_le_add (le_max_right _ _) le_rfl))


/-- The common links spend at most a-1 full lengths per direction.
The matching pair saves a full length, up to two individual roundings. -/
lemma sum_bound [Nonempty E] (D cap own : E → ℝ) {s ε L : ℝ}
    (he : 0 < ε) (tiny : 4*(Fintype.card E:ℝ)^2*ε ≤ 1/2)
    (gap : L+1 < ∑ e, D e)
    (hc : ∀ e, cap e ≤ s*D e+4*ε)
    (ho : ∀ e, own e ≤ (s-1)*D e+2*ε) :
    L + (∑ e, (((Fintype.card E:ℝ)-1)*cap e + own e)) + 1/2 <
      (Fintype.card E:ℝ)*s*(∑ e, D e) := by
  let a := (Fintype.card E:ℝ)
  have ha : 0 ≤ a-1 := sub_nonneg.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have item (e : E) : (a-1)*cap e + own e ≤ (a*s-1)*D e + 4*a*ε := by
    linarith only [mul_le_mul_of_nonneg_left (hc e) ha,ho e,he]
  have h := sum_le_sum (s:=univ) fun e _ => item e
  rw [sum_add_distrib (f:=fun e => (a*s-1)*D e),←mul_sum,sum_const,card_univ,nsmul_eq_mul] at h
  unfold a at h
  linarith only [h,gap,tiny]

end FiniteStock.Shifts.Second
end
