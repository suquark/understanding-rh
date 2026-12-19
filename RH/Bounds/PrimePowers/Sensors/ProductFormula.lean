module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Geometry.Approximation.Cut
import RH.Coefficients.Masks.Defs
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Sectors.Law
import RH.Coefficients.Masks.Reindex
import RH.Coefficients.Masks.Read
import RH.Coefficients.Masks.Integrable

public import RH.Prices.Rules.ProductFormula
public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Prices.Rules.Defs
public import RH.Digits.Arithmetic.Defs
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
import RH.Coefficients.Bose.Basic

import RH.Digits.Arithmetic.Width
import RH.Bounds.PrimePowers.Readout.Defs
import RH.Bounds.PrimePowers.Readout.Read
import RH.Bounds.PrimePowers.Sensors.Read
import RH.Bounds.PrimePowers.Sensors.Sensor

/-! The head receives a fixed damping rate. A separate smaller
rate on the sides will preserve the original row and all tap indices. -/
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

open OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Topology RealInnerProductSpace

namespace Tent

/-- Cost paid on a half line. -/
def fee (p d x : ℝ) : ℝ := if d < x then p else 0

lemma fee_nonneg {p : ℝ} (hp : 0 ≤ p) (d x : ℝ) : 0 ≤ fee p d x :=
  ite_nonneg hp le_rfl

variable {p q d t : ℝ}

lemma budget (ht : 0 < t) (hp : 0 ≤ p) (hd : 0 < d)
    {f : PL}
    (h : ∀ X : Plane, f X ≤ fee p d (X 0)) : quote t f ≤ p/d := by
  apply Paid.bound _ (div_nonneg hp hd.le)
  refine BoseInsertion.Setup.quote_cut ht norm_axis hd hp (fun X hx => ?_) (fun X => ?_)
  · rw [axis_inner] at hx
    simpa [fee,not_lt.mpr hx] using h X
  · exact (h X).trans (by unfold fee; split <;> first | exact hp | exact le_rfl)

variable {s : Tent} (r : ℝ) {x : ℝ}

private lemma row_damp : (s.damp r p q).row x = s.row x - max r 0 :=
  Line.lower_apply ..

private lemma f_damp (hp : 0 ≤ p) :
    (s.damp r p q).f x = s.f x - (max r 0 + p) := by
  apply eq_of_forall_ge_iff
  intro
  simp only [f_le, sub_le_iff_le_add, damp, Line.lower_apply, max_eq_left hp]

private lemma g_damp (hq : 0 ≤ q) :
    s.g x ≤ (s.damp r p q).g x + (max r 0 + q) := by
  rw [g_le]
  constructor
  · have h := (s.damp r p q).row_le x
    rw [row_damp] at h
    linarith only [h, hq]
  · intro j
    rw [← sub_le_iff_le_add, ← Line.lower_apply]
    nth_rw 1 [← max_eq_left hq]
    exact (s.damp r p q).side_le x j

private lemma g_undamped (x : ℝ) :
    (s.damp r p 0).g x ≤ s.g x - max r 0 := by
  apply (s.damp r p 0).g_le.mpr
  constructor
  · rw [row_damp]
    exact sub_le_sub (s.row_le x) le_rfl
  · intro j
    change ((s.side j).lower (max r 0 + max 0 0)) x ≤ _
    rw [Line.lower_apply,max_self,add_zero]
    exact sub_le_sub (s.side_le x j) le_rfl

open scoped Classical

/-- The inverse radius is one plus a finite sum of ratios.
Each ratio measures the closing speed of one side divided by its gap at zero. -/
def rowScale (s : Tent) : ℝ :=
  1 + ∑ j, |(s.side j).a - s.row.a| / (s.row.b - (s.side j).b)

lemma rowScale_pos (s : Tent) : 0 < s.rowScale :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ =>
    div_nonneg (abs_nonneg _) (sub_nonneg.mpr (s.side_lt j).le))

lemma row_near (s : Tent) (P : Plane) (h : ‖P‖ ≤ 1 / s.rowScale) :
    s.g (P 0) = s.row (P 0) := by
  refine le_antisymm (s.g_le.mpr ⟨le_rfl, fun j => ?_⟩) (s.row_le _)
  let rate j := |(s.side j).a - s.row.a| / (s.row.b - (s.side j).b)
  have hrate : rate j ≤ s.rowScale :=
    (Finset.single_le_sum (fun k _ => show 0 ≤ rate k from
      div_nonneg (abs_nonneg _) (sub_nonneg.mpr (s.side_lt k).le))
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have pos := s.rowScale_pos
  have gap := sub_pos.mpr (s.side_lt j)
  have m := (div_le_iff₀ gap).mp hrate
  have loss : ((s.side j).a - s.row.a) * P 0 ≤ s.row.b - (s.side j).b := by
    calc
      _ ≤ |(s.side j).a - s.row.a| * |P 0| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (s.rowScale * (s.row.b - (s.side j).b)) * (1 / s.rowScale) :=
        mul_le_mul m ((PiLp.norm_apply_le P 0).trans h) (abs_nonneg _)
          (mul_pos pos gap).le
      _ = _ := by field_simp
  rw [Line.apply,Line.apply]
  linarith only [loss]

private lemma dummy_formula (s : Tent) (P : Plane) :
    s.mask.dummyProfile P = max (s.f (P 0)) (s.g (P 0)) - s.row (P 0) := by
  have hr : s.mask.row () P = s.row (P 0) := Line.pair_apply ..
  rw [Mask.dummyProfile_apply, Fintype.sum_unique, mask_headProfile, mask_sideProfile,
    mask_profile, hr, W]
  linarith only [min_add_max (s.f (P 0)) (s.g (P 0))]

private lemma drops (hp : 0 ≤ p) (hq : 0 ≤ q) (hqp : q ≤ p) (x : ℝ) :
    s.f x ≤ (s.damp r p q).f x + (max r 0 + p) ∧
    s.g x ≤ (s.damp r p q).g x + (max r 0 + p) :=
  ⟨by rw [f_damp r hp, sub_add_cancel], (g_damp r hq).trans (by gcongr)⟩

lemma reading_fee (hd : s.ValidCut d) (hp : 0 ≤ p) (hq : 0 ≤ q) (hqp : q ≤ p) (x : ℝ) :
    (s.lower r).W x ≤ max ((s.damp r p q).W x) 0 + fee p d x := by
  rw [W_lower, fee]
  split_ifs with hx
  · obtain ⟨a,b⟩ := drops (s:=s) r hp hq hqp x
    have h := min_le_min a b
    rw [min_add_add_right] at h
    change s.W x ≤ (s.damp r p q).W x + (max r 0 + p) at h
    linarith only [h,le_max_left ((s.damp r p q).W x) 0]
  · linarith only [hd.nonpos (le_of_not_gt hx),le_max_right ((s.damp r p q).W x) 0,le_max_right r 0]

end Tent
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
