import RH.Digits.Splitting.BinaryChoicePlane
import RH.Geometry.Width.Width
import RH.Geometry.Width.Generate

/-!
The two tips used by the binary program are a+b and a-b. The widths
of the two new cells can overcount the width of their hull only where
both tips on opposite sides contribute. Bounding the smaller support by
the second difference of two segment supports avoids choosing an angle.
-/

namespace UniformDigits.BinaryBound
open BinaryChoice
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Cell
open scoped Classical RealInnerProductSpace
noncomputable section

variable {L Z : ℝ} {v : Plane}

private def pair (a b : Plane) : Cell := seg (a + b) ⊔ seg (a - b)

private theorem overlap {x y u h k : ℝ} (hu : 0 ≤ u)
    (hh : h ≤ max u (max (max x 0) (max y 0)))
    (hk : k ≤ max u (max (max (-x) 0) (max (-y) 0))) :
    h + k + max (x + y) 0 ≤ u + max h k + (max x 0 + max y 0) := by
  have bound (s t : ℝ) : max u (max (max s 0) (max t 0)) ≤ u + (max s 0 + max t 0) := by
    have := le_max_right s 0
    have := le_max_right t 0
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  rcases le_total (x + y) 0 with hlo | hhi
  · rw [max_eq_right hlo]
    linarith only [hh.trans (bound x y), le_max_right h k]
  · have rel (s : ℝ) : max (-s) 0 = max s 0 - s := by
      rw [← max_sub_sub_right, sub_self, zero_sub, max_comm]
    have he := hk.trans (bound _ _)
    rw [rel, rel] at he
    rw [max_eq_left hhi]
    linarith only [he, le_max_left h k]

/-- The old sites U may already cover some or all of a tip. -/
private theorem defect {a b : Plane} {A B : Cell} (U : Cell)
    (ha : A ≤ pair a b) (hb : B ≤ pair (-a) (-b)) :
    (U ⊔ A).width + ((U ⊔ B).width - U.width) - (U ⊔ A ⊔ B).width ≤
      ‖a + b‖ + ‖a - b‖ - (‖a‖ + ‖a‖) := by
  have h : (U ⊔ A) + (U ⊔ B) + (seg a + seg a) ≤
      U + ((U ⊔ A) ⊔ (U ⊔ B)) + (seg (a + b) + seg (a - b)) := by
    rw [← support_le_support]
    intro P
    have hx := support_mono (sup_le_sup_left ha U) P
    have hy := support_mono (sup_le_sup_left hb U) P
    simp only [pair, ← neg_add, ← neg_sub', support_sup, PL.sup_apply, support_seg,
      inner_neg_left] at hx hy
    have hxy := overlap (U.support_nonneg_apply P) hx hy
    have dbl (s : ℝ) : max (s + s) 0 = max s 0 + max s 0 := by
      rcases le_total s 0 with h | h
      · rw [max_eq_right h, max_eq_right (add_nonpos h h), zero_add]
      · rw [max_eq_left h, max_eq_left (add_nonneg h h)]
    rw [inner_add_left, inner_sub_left, show ⟪a,P⟫ + ⟪b,P⟫ + (⟪a,P⟫ - ⟪b,P⟫) =
       ⟪a,P⟫ + ⟪a,P⟫ by ring, dbl] at hxy
    simp only [support_add, PL.add_apply, support_sup, PL.sup_apply, support_seg,
      inner_add_left, inner_sub_left]
    exact hxy
  have hw := width_mono h
  rw [show (U ⊔ A) ⊔ (U ⊔ B) = (U ⊔ A) ⊔ B by
    rw [← sup_assoc, sup_eq_left.mpr le_sup_left]] at hw
  simp only [width_add, width_seg] at hw
  linarith only [hw]

private theorem normal_sq (hv : v ≠ 0) : ‖normalScale v • v‖ ^ 2 ≤ 2 := by
  let u := normalScale v • v
  have hc := (normal_ok hv).1
  have hp : 0 < max |v 0| |v 1| := (inv_pos.mp hc)
  have hu : max |u 0| |u 1| = 1 := by
    simp only [u, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
    rw [← mul_max_of_nonneg _ _ hc.le, normalScale, inv_mul_cancel₀ hp.ne']
  have h := max_le_iff.mp hu.le
  change ‖u‖ ^ 2 ≤ 2
  rw [plane_norm_sq]
  have h0 := pow_le_pow_left₀ (abs_nonneg _) h.1 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  rw [sq_abs] at h0 h1
  linarith only [h0, h1]

private theorem turn_norm (w : Plane) : ‖transverse w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [plane_norm_sq, plane_norm_sq]
  simp [transverse, add_comm]

private theorem opposite (L Z : ℝ) (v : Plane) :
    let u := normalScale v • v
    hull (tips L Z (-v)) = pair (-(-L • u)) (-((2 * Z) • transverse u)) := by
  have tr (w : Plane) : transverse (-w) = -transverse w := by
    ext i
    fin_cases i <;> simp [transverse]
  have he : normalScale (-v) • (-v) = -(normalScale v • v) := by simp [normalScale]
  simp only [tips, he, tr, smul_neg, hull_insert, hull_singleton, pair]

/-- This includes the case when a subdivision uses subsets of the
original triangles. The positive and negative transverse offsets have
size 2Z before the common coordinate normalization. -/
theorem subset_bounds (hv : v ≠ 0) (hL : 0 < L) (hz : 0 ≤ Z) (hr : 2 * Z ≤ L)
    (S A B : Finset Plane) (ha : hull A ≤ hull (tips L Z v))
    (hb : hull B ≤ hull (tips L Z (-v))) :
    0 ≤ (hull (S ∪ B)).width - (hull S).width ∧
    (hull (S ∪ B)).width - (hull S).width ≤ 4 * L ∧
    (hull (S ∪ A)).width + ((hull (S ∪ B)).width - (hull S).width) -
      (hull ((S ∪ A) ∪ B)).width ≤ 8 * Z ^ 2 / L := by
  let u := normalScale v • v
  let a := -L • u
  let b := (2 * Z) • transverse u
  have ha' : hull A ≤ pair a b := by
    simpa only [tips, hull_insert, hull_singleton, pair] using ha
  have hb' : hull B ≤ pair (-a) (-b) := by rw [opposite] at hb; exact hb
  have hna : ‖a‖ = L * ‖u‖ := by
    rw [show a = -L • u from rfl, norm_smul, norm_neg, Real.norm_of_nonneg hL.le]
  have hnb : ‖b‖ = 2 * Z * ‖u‖ := by
    rw [show b = (2 * Z) • transverse u from rfl, norm_smul, turn_norm,
      Real.norm_of_nonneg (by positivity)]
  have hl : L ≤ ‖a‖ := hna.symm ▸ le_mul_of_one_le_right hL.le (normal_ok hv).2
  have hsq : ‖a‖ ^ 2 ≤ 2 * L ^ 2 := by
    rw [hna, mul_pow, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (normal_sq hv) (sq_nonneg _)
  have hba : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [hna, hnb]
    gcongr
  have hp := parallelogram_law_with_norm ℝ a b
  simp only [hull_union]
  refine ⟨sub_nonneg.mpr (width_mono le_sup_left), ?_, ?_⟩
  · apply (sub_le_iff_le_add'.mpr (width_sup_le _ _)).trans
    apply (width_mono hb').trans
    apply (width_sup_le _ _).trans
    rw [width_seg, width_seg, ← neg_add, ← neg_sub', norm_neg, norm_neg]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hp, hsq, hba, sq_nonneg (‖a + b‖ - ‖a - b‖)]
  · apply (defect (hull S) ha' hb').trans
    have hbb : ‖b‖ ^ 2 ≤ 8 * Z ^ 2 := by
      rw [hnb, mul_pow]
      have hw : ‖u‖ ^ 2 ≤ 2 := normal_sq hv
      nlinarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg (2 * Z))]
    apply le_trans _ (show ‖b‖ ^ 2 / ‖a‖ ≤ 8 * Z ^ 2 / L by gcongr)
    rw [le_div_iff₀ (hL.trans_le hl)]
    nlinarith only [hp, sq_nonneg (‖a + b‖ - ‖a‖), sq_nonneg (‖a - b‖ - ‖a‖)]

theorem tips_bounds (hv : v ≠ 0) (hL : 0 < L) (hz : 0 ≤ Z) (hr : 2 * Z ≤ L)
    (S : Finset Plane) :
    let A := tips L Z v
    let B := tips L Z (-v)
    0 ≤ (hull (S ∪ B)).width - (hull S).width ∧
    (hull (S ∪ B)).width - (hull S).width ≤ 4 * L ∧
    (hull (S ∪ A)).width + ((hull (S ∪ B)).width - (hull S).width) -
      (hull ((S ∪ A) ∪ B)).width ≤ 8 * Z ^ 2 / L :=
  subset_bounds hv hL hz hr S _ _ le_rfl le_rfl

end
end UniformDigits.BinaryBound
