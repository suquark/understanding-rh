module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Width.Cell
import RH.Geometry.Width.Width

/-!
# Walls for binary splits

As in the manuscript we use pointed triangles, with long axial and
shorter transverse directions. For normal `n` of a halfspace, we want
support *outside* the halfspace (also on boundary), so place two tips
in the `-n` direction with opposite transverse shifts.

The width-defect estimate at the heart of the fan split is proved
using a second difference of norm. This avoids explicit arc estimates.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Cell

private def triangle (a b : Plane) : Cell :=
  seg (a + b) ⊔ seg (a - b)

private def perp (v : Plane) : Plane :=
  !₂[v 1, -v 0]

/-- Positive rescaling of the input normal, using rational arithmetic
on rational coordinates. A nonzero normal has a coordinate of modulus 1. -/
private def unitBox (v : Plane) : Plane :=
  (max |v 0| |v 1|)⁻¹ • v

private def length₁ (v : Plane) : ℝ := |v 0| + |v 1|

private def factor (v : Plane) : ℝ := 4 / length₁ (unitBox v) - 1

private lemma limits {v : Plane} (hv : v ≠ 0) :
    1 ≤ ‖unitBox v‖ ∧ 1 ≤ factor v ∧ factor v * ‖unitBox v‖ ≤ 3 ∧
    ‖unitBox v‖ + factor v * ‖unitBox v‖ ≤ 4 := by
  let m := max |v 0| |v 1|
  have hp : 0 < m := by
    by_contra! h
    apply hv
    have := max_le_iff.mp h
    have h0 := abs_nonpos_iff.mp this.1
    have h1 := abs_nonpos_iff.mp this.2
    ext i
    fin_cases i <;> simp [h0, h1]
  let u := unitBox v
  have hu : max |u 0| |u 1| = 1 := by
    simp only [u, unitBox, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv]
    change max (|m|⁻¹ * |v 0|) (|m|⁻¹ * |v 1|) = 1
    rw [abs_of_pos hp, ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hp.le)]
    exact inv_mul_cancel₀ hp.ne'
  have ht := max_le_iff.mp hu.le
  have hn : 1 ≤ ‖u‖ := by
    rw [← hu, max_le_iff]
    constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
      rw [sq_abs, plane_norm_sq] <;> linarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have h₁ : ‖u‖ ≤ length₁ u := by
    unfold length₁
    apply le_of_sq_le_sq _ (by positivity)
    rw [plane_norm_sq, add_sq, sq_abs, sq_abs]
    linarith [show 0 ≤ 2 * |u 0| * |u 1| by positivity]
  have h₂ : length₁ u ≤ 2 := by unfold length₁; linarith
  have hpos : 0 < length₁ u := by linarith
  have ht1 : 1 ≤ factor v := by
    change 1 ≤ 4 / length₁ u - 1
    rw [le_sub_iff_add_le, le_div_iff₀ hpos]
    linarith
  have hb : ‖u‖ + factor v * ‖u‖ ≤ 4 := by
    rw [← one_add_mul, factor, add_sub_cancel, div_mul_eq_mul_div]
    exact (div_le_iff₀ hpos).mpr (by linarith)
  exact ⟨hn, ht1, by change (factor v * ‖u‖ ≤ 3); linarith, hb⟩

private def axial (Q : ℝ) (v : Plane) : Plane :=
  Q ^ 210 • -unitBox v

private def transverse (Q : ℝ) (v : Plane) : Plane :=
  Q ^ 10 • (factor v • perp (unitBox v))

/-- Wall for the halfspace with (inner) normal `v`. -/
public def wall (Q : ℝ) (v : Plane) : Cell :=
  triangle (axial Q v) (transverse Q v)

open scoped Classical in
/-- Explicit generators, with no decision about whether either tip is extreme. -/
public def tips (Q : ℝ) (v : Plane) : Finset Plane :=
  {axial Q v + transverse Q v, axial Q v - transverse Q v}

public lemma hull_tips (Q : ℝ) (v : Plane) : Cell.hull (tips Q v) = wall Q v := by
  rw [tips, Cell.hull_insert, Cell.hull_singleton, wall, triangle]

private lemma perp_neg (v : Plane) : perp (-v) = -perp v := by
  ext i; fin_cases i <;> simp [perp]

private lemma perp_norm (v : Plane) : ‖perp v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [plane_norm_sq, plane_norm_sq]
  simp [perp, add_comm]

private lemma wall_neg (Q : ℝ) (v : Plane) :
    wall Q (-v) = triangle (-axial Q v) (-transverse Q v) := by
  have hu : unitBox (-v) = -unitBox v := by simp [unitBox]
  have ht : factor (-v) = factor v := by simp [factor, length₁, hu]
  simp [wall, axial, transverse, perp_neg, hu, ht]

/-- Specific wall tips for the gap split. -/
public lemma gap_tips (Q : ℝ) :
    ∃ v : Plane, v ≠ 0 ∧ v = !₂[0,1] ∧
      seg !₂[3 * Q ^ 10, -(Q ^ 210)] ≤ wall Q v ∧
      seg !₂[3 * Q ^ 10,   Q ^ 210] ≤ wall Q (-v) := by
  let v : Plane := !₂[0, 1]
  have hv : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, plane_norm_sq]
    simp [v]
  have hn : unitBox v = v := by simp [unitBox, v]
  have ht : factor v = 3 := by rw [factor,hn]; norm_num [length₁,v]
  refine ⟨v, norm_pos_iff.mp (hv ▸ zero_lt_one), rfl, ?_, ?_⟩
  · have : axial Q v + transverse Q v = !₂[3 * Q ^ 10, -(Q ^ 210)] := by
      rw [axial, transverse, hn, ht]
      ext i; fin_cases i <;> simp [v, perp]; ring
    rw [← this, wall, triangle]
    exact le_sup_left
  · have : -axial Q v - -transverse Q v = !₂[3 * Q ^ 10, Q ^ 210] := by
      rw [axial, transverse, hn, ht]
      ext i; fin_cases i <;> simp [v, perp]; ring
    rw [← this, wall_neg, triangle]
    exact le_sup_right

/-! ## Support -/

private lemma norm_le_components (P : Plane) {n : Plane} (hn : 1 ≤ ‖n‖) :
    ‖P‖ ≤ |⟪n, P⟫| + |⟪perp n, P⟫| := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    ‖P‖ ^ 2 ≤ ‖n‖ ^ 2 * ‖P‖ ^ 2 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)
    _ = ⟪n, P⟫ ^ 2 + ⟪perp n, P⟫ ^ 2 := by
      rw [plane_norm_sq, plane_norm_sq, plane_inner, plane_inner]
      simp [perp]; ring
    _ ≤ _ := by
      rw [add_sq, sq_abs, sq_abs]
      gcongr
      exact le_add_of_nonneg_right (by positivity)

private lemma triangle_support (a b P : Plane) :
    ⟪a, P⟫ + |⟪b, P⟫| ≤ (triangle a b).support P := by
  simp only [triangle, support_sup, PL.sup_apply, support_seg, inner_add_left, inner_sub_left]
  rw [abs_eq_max_neg, add_max]
  exact max_le_max (le_max_left ..) (le_max_left ..)

variable {Q : ℝ} {v : Plane}

/-- The wall has large support on failure of the strict halfspace test. -/
public lemma wall_support (hQ : 1 ≤ Q) (hv : v ≠ 0)
    {P : Plane} (hp : ⟪v, P⟫ ≤ 0) :
    Q * ‖P‖ ≤ (wall Q v).support P := by
  have q := zero_le_one.trans hQ
  obtain ⟨hu,ht,-,-⟩ := limits hv
  have ht0 := zero_le_one.trans ht
  have hn : ⟪unitBox v, P⟫ ≤ 0 := by
    rw [unitBox, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hp
  apply (mul_le_mul_of_nonneg_left
    (norm_le_components P hu) q).trans
  unfold wall
  apply le_trans _ (triangle_support ..)
  rw [mul_add, axial, transverse, real_inner_smul_left, inner_neg_left,
    ← abs_of_nonpos hn, real_inner_smul_left, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ Q ^ 10),
    real_inner_smul_left, abs_mul, abs_of_nonneg ht0, ← mul_assoc]
  gcongr
  · exact le_self_pow₀ hQ (by decide)
  · exact (le_self_pow₀ (n := 10) hQ (by decide)).trans
      (le_mul_of_one_le_right (by positivity) ht)

/-! ## Width defect -/

/-- At fixed momentum, let `x,y` be the evaluations of the two tips, `a` of
their midpoint. The two triangle supports and consequently the change in width
modularity are controlled using only these three numbers: the defect is at
most the second-difference expression `x₊ + y₊ - 2a₊`. -/
private lemma overlap_bound (u x y a : ℝ) (hu : 0 ≤ u) (e : x + y = a + a) :
    let h := max u (max (max x 0) (max y 0))
    let k := max u (max (max (-x) 0) (max (-y) 0))
    h + k + (max a 0 + max a 0) ≤ u + max h k + (max x 0 + max y 0) := by
  intro h k
  have aux (x y : ℝ) :
      max u (max (max x 0) (max y 0)) ≤ u + (max x 0 + max y 0) := by
    have hx := le_max_right x 0
    have hy := le_max_right y 0
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha]
    have : h ≤ u + (max x 0 + max y 0) := aux x y
    linarith [le_max_right h k]
  · rw [max_eq_left ha]
    have rel (z : ℝ) : max (-z) 0 = max z 0 - z := by
      rw [← max_sub_sub_right, sub_self, zero_sub, max_comm]
    have : k ≤ u + (max (-x) 0 + max (-y) 0) := aux (-x) (-y)
    rw [rel, rel] at this
    linarith [le_max_left h k]

private lemma defect_set (U : Cell) (a b : Plane) :
    let A := U ⊔ triangle a b
    let B := U ⊔ triangle (-a) (-b)
    A + B + (seg a + seg a) ≤
      U + (A ⊔ B) + (seg (a + b) + seg (a - b)) := by
  dsimp only
  rw [← support_le_support]
  intro P
  simp only [triangle, ← neg_add, ← neg_sub', support_add, support_sup,
    PL.add_apply, PL.sup_apply, support_seg, inner_neg_left]
  apply overlap_bound _ _ _ _ (U.support_nonneg_apply P)
  rw [inner_add_left, inner_sub_left]
  ring

/-- The norm second difference at `a` with step `b`, bounded by a quadratic
using the parallelogram law. -/
private lemma defect_norm (a b : Plane) :
    (‖a + b‖ + ‖a - b‖ - (‖a‖ + ‖a‖)) * ‖a‖ ≤ ‖b‖ ^ 2 := by
  linarith [parallelogram_law_with_norm ℝ a b,
    sq_nonneg (‖a + b‖ - ‖a‖), sq_nonneg (‖a - b‖ - ‖a‖)]

private lemma axial_norm (Q : ℝ) (v : Plane) :
    ‖axial Q v‖ = Q ^ 210 * ‖unitBox v‖ := by
  rw [axial, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]

private lemma transverse_norm (Q : ℝ) (hv : v ≠ 0) :
    ‖transverse Q v‖ = Q ^ 10 * (factor v * ‖unitBox v‖) := by
  rw [transverse, norm_smul, norm_smul, perp_norm,
    Real.norm_of_nonneg (by positivity : 0 ≤ Q ^ 10),
    Real.norm_of_nonneg (zero_le_one.trans (limits hv).2.1)]

/-- Width defect bound for the two children at the cut. -/
public lemma wall_defect (hQ : 0 < Q) (hv : v ≠ 0) (U : Cell) :
    let A := U ⊔ wall Q v
    let B := U ⊔ wall Q (-v)
    A.width + B.width - U.width - (A ⊔ B).width ≤ 9 / Q ^ 190 := by
  let a := axial Q v
  let b := transverse Q v
  rw [wall_neg]
  have h := width_mono (defect_set U a b)
  obtain ⟨hu,ht,hb,-⟩ := limits hv
  have ha : Q ^ 210 ≤ ‖a‖ := by
    rw [axial_norm]
    exact le_mul_of_one_le_right (by positivity) hu
  have hb' : ‖b‖ ≤ Q ^ 10 * 3 := by
    rw [transverse_norm Q hv]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  simp only [width_add, width_seg] at h
  calc
    _ ≤ ‖a + b‖ + ‖a - b‖ - (‖a‖ + ‖a‖) := by
      unfold wall
      linarith only [h]
    _ ≤ ‖b‖ ^ 2 / ‖a‖ :=
      (le_div_iff₀ (lt_of_lt_of_le (by positivity) ha)).mpr
        (defect_norm ..)
    _ ≤ (Q ^ 10 * 3) ^ 2 / Q ^ 210 := by gcongr
    _ = _ := by
      field_simp
      ring

/-- Cost scale of a single additional wall. -/
public lemma wall_width (hQ : 1 ≤ Q) (hv : v ≠ 0) (U : Cell) :
    (U ⊔ wall Q v).width - U.width ≤ 8 * Q ^ 210 := by
  let a := axial Q v
  let b := transverse Q v
  apply (sub_le_iff_le_add'.mpr (U.width_sup_le _)).trans
  apply ((seg (a + b)).width_sup_le (seg (a - b))).trans
  rw [width_seg, width_seg]
  have h10 : Q ^ 10 ≤ Q ^ 210 := pow_le_pow_right₀ hQ (by decide)
  obtain ⟨hu, ht, -, hw⟩ := limits hv
  have ht0 := zero_le_one.trans ht
  have h : ‖a‖ + ‖b‖ ≤ Q ^ 210 * 4 := by
    rw [axial_norm, transverse_norm Q hv]
    calc
      _ ≤ Q ^ 210 * ‖unitBox v‖ + Q ^ 210 * (factor v * ‖unitBox v‖) := by gcongr
      _ ≤ _ := by rw [← mul_add]; gcongr
  linarith [norm_add_le a b, norm_sub_le a b]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
