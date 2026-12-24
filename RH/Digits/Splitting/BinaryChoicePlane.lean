-- Modified for the v2 source cleanup. See NOTICE.
import RH.Digits.Arithmetic.OneCompute
import RH.Digits.Holdings.OneHold
import RH.Digits.Labels.Cell
import RH.Geometry.Width.Cell

/-!
At a fixed pair of input packets, intersect the tag deductions at the
vertices of a polygon and combine their independent reads on the hull.
The two tips of each cut yield the required support on its forbidden
half-plane, including the boundary line.
-/

namespace UniformDigits.BinaryChoice
open OneFan (Point)
open OneHold (Outside)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
  (View Cell axis plane_inner plane_norm_sq axis_inner)
open scoped RealInnerProductSpace
noncomputable section

variable {I : Type} {R Ω : Type*} [CommRing R] {m n : ℕ} {q : ℤ}
variable {d : TagStep.Rules R Point Ω m} {φ : (I → ℤ) →+* R}
variable {V : View Plane I} {H : PositiveRead.Rules Cell I q}
variable {Z a b : ℝ} {U : Cell} {v : Plane}

def vec (p : Point) : Plane := !₂[p.1,p.2]

theorem radius_le_norm (p : Point) : OneHold.radius p ≤ ‖vec p‖ := by
  have e : ‖vec p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := plane_norm_sq _
  apply max_le <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    rw [sq_abs, e] <;> linarith only [sq_nonneg p.1, sq_nonneg p.2]

variable (support : ∀ U p, H.support U p = U.support (vec p))
variable (read : ∀ {U : Cell} {x : I → ℤ}, V.center.HoldsOn U.vertices x → H.read U x)

/-- The raw holdings use the convexity and local operations of View.
Only the finite list of vertices has to give an initial read. -/
def plane (V : View Plane I) (H : PositiveRead.Rules Cell I q)
    (support : ∀ U p, H.support U p = U.support (vec p))
    (read : ∀ {U : Cell} {x : I → ℤ}, V.center.HoldsOn U.vertices x → H.read U x) :
    OneHold.Plane H where
  seg u := Cell.seg (vec u)
  project u p := by rw [support, Cell.support_seg, plane_inner]; rfl
  nonneg U p := by rw [support]; exact U.support_nonneg_apply _
  held U x := V.center.HoldsOn U x
  read h := read (h.subset (Cell.vertices_subset _))

theorem seed
    (actual : ∀ {U : Cell} {x : I → ℤ}, V.center.HoldsOn U.vertices x →
      d.F (φ x) 0 (fun _ p => U.support (vec p) ≤ 7/8)) :
    OneHold.Seed (plane V H support read) d φ := by
  intro U x h
  change V.center.HoldsOn U x at h
  exact d.weak (actual (U := U) (h.subset U.vertices_subset)) fun _ p hp => by
    rw [support]; exact hp

/-- The guarantee from a single pair of tips, including the dividing line. -/
def Wall (Z : ℝ) (v : Plane) (U : Cell) : Prop :=
  ∀ P : Plane, ⟪v, P⟫ ≤ 0 → Z * ‖P‖ ≤ U.support P

def transverse (v : Plane) : Plane := !₂[-v 1,v 0]

/-- The tips used in the manuscript are −L n ± R t. The normal n
may be a positive multiple of v. The transverse vector t is the
quarter-turn of n. No estimate in this proof divides by a projection. -/
theorem of_tips {c L R : ℝ} (hc : 0 < c) (hn : 1 ≤ ‖c • v‖)
    (hz : 0 ≤ Z) (hL : Z ≤ L) (hR : Z ≤ R)
    (plus : -L • (c • v) + R • transverse (c • v) ∈ U)
    (minus : -L • (c • v) - R • transverse (c • v) ∈ U) :
    Wall Z v U := by
  let w := c • v
  intro P hP
  have hn' : ⟪w,P⟫ ≤ 0 := by
    rw [show w = c • v from rfl, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le hP
  have norm : ‖P‖ ≤ |⟪w,P⟫| + |⟪transverse w,P⟫| := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ ‖w‖ ^ 2 * ‖P‖ ^ 2 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)
      _ = ⟪w,P⟫ ^ 2 + ⟪transverse w,P⟫ ^ 2 := by
        rw [plane_norm_sq, plane_norm_sq, plane_inner, plane_inner]
        simp [transverse]
        ring
      _ ≤ _ := by
        rw [add_sq, sq_abs, sq_abs]
        linarith only [mul_nonneg (abs_nonneg ⟪w,P⟫) (abs_nonneg ⟪transverse w,P⟫)]
  apply (mul_le_mul_of_nonneg_left norm hz).trans
  rw [mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_right hL (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hR (abs_nonneg _))).trans ?_
  have hp := U.inner_le_support plus P
  have hm := U.inner_le_support minus P
  have e : ⟪w,P⟫ = c * ⟪v,P⟫ := by rw [show w = c • v from rfl, real_inner_smul_left]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, ← e] at hp hm
  rw [abs_of_nonpos hn', abs_eq_max_neg, mul_max_of_nonneg _ _ (hz.trans hR), add_max]
  change -L * ⟪w,P⟫ + R * ⟪transverse w,P⟫ ≤ _ at hp
  change -L * ⟪w,P⟫ - R * ⟪transverse w,P⟫ ≤ _ at hm
  exact max_le (by linarith only [hp]) (by linarith only [hm])

/-- For slope a the first triangle is strong below the line and the
opposite triangle above it, each including the line itself. -/
def normal (a : ℝ) : Plane := !₂[-a,1]

theorem normal_ne (a : ℝ) : normal a ≠ 0 := by
  intro e
  have h := congrArg (fun x : Plane => x 1) e
  norm_num [normal] at h

theorem inside (h : a ≤ b) (p : Point)
    (x : 0 < ⟪normal a,vec p⟫) (y : 0 < ⟪-normal b,vec p⟫) :
    0 < p.1 ∧ a * p.1 < p.2 ∧ p.2 < b * p.1 := by
  norm_num [normal, vec, plane_inner] at x y
  refine ⟨?_, by linarith only [x], by linarith only [y]⟩
  exact lt_of_not_ge fun h' => by linarith only [x,y,mul_le_mul_of_nonpos_right h h']

section Lines
variable {D : OneBox.Layout} (f : D.layout.Fan)

def line (n : ℕ) : Plane :=
  RowGrid.angle D n • ((f.b - f.a)⁻¹ • !₂[-f.a,1]) - axis

theorem line_dot (n : ℕ) (p : Point) :
    ⟪line (D := D) f n,vec p⟫ = RowGrid.angle D n * (f.coord p).2 - p.1 := by
  rw [line, inner_sub_left, axis_inner, real_inner_smul_left, real_inner_smul_left, plane_inner]
  change RowGrid.angle D n * ((f.b - f.a)⁻¹ * (-f.a * p.1 + 1 * p.2)) - p.1 =
    RowGrid.angle D n * Paired.right f.a f.b p.1 p.2 - p.1
  unfold Paired.right
  ring

end Lines

/-- Scaling by the larger absolute coordinate is rational on rational
vectors and makes at least one coordinate have absolute value one. -/
def normalScale (v : Plane) := (max |v 0| |v 1|)⁻¹

theorem normal_ok (hv : v ≠ 0) :
    0 < normalScale v ∧ 1 ≤ ‖normalScale v • v‖ := by
  have hp : 0 < max |v 0| |v 1| := by
    by_contra! h
    obtain ⟨h₀,h₁⟩ := max_le_iff.mp h
    apply hv
    ext i
    fin_cases i <;> simp [abs_nonpos_iff.mp h₀, abs_nonpos_iff.mp h₁]
  have hc : 0 < normalScale v := inv_pos.mpr hp
  let w := normalScale v • v
  have hu : max |w 0| |w 1| = 1 := by
    simp only [w, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
    rw [← mul_max_of_nonneg _ _ hc.le, normalScale, inv_mul_cancel₀ hp.ne']
  refine ⟨hc, ?_⟩
  rw [← hu]
  exact radius_le_norm (w 0, w 1) |>.trans_eq (by
    congr 1
    ext i
    fin_cases i <;> rfl)

open scoped Classical in
/-- For integral strength Z the transverse distance is exactly 2Z. -/
def tips (L Z : ℝ) (v : Plane) : Finset Plane :=
  let w := normalScale v • v
  {-L • w + (2*Z) • transverse w, -L • w - (2*Z) • transverse w}

theorem tips_bound {L : ℝ} (hz : 0 ≤ Z) (hl : Z ≤ L)
    (hv : v ≠ 0) (h : (tips L Z v : Set Plane) ⊆ U) : Wall Z v U := by
  obtain ⟨hc,hn⟩ := normal_ok hv
  apply of_tips (R := 2*Z) hc hn hz hl (by linarith only [hz])
  · exact h (by simp [tips])
  · exact h (by simp [tips])

open scoped Classical in
def corners (L Z a b : ℝ) : Finset Plane :=
  tips L Z (normal a) ∪ tips L Z (-normal b)

section Pair
variable {D : OneBox.Layout} (f : D.layout.Fan)

theorem line_ne (n : ℕ) : line (D := D) f n ≠ 0 := by
  intro e
  have h := congrArg (fun x : Plane => x 1) e
  have hp : 0 < RowGrid.angle D n := zero_lt_one.trans (RowGrid.gt D n)
  have hg := sub_pos.mpr f.bounds.gap
  simp [line, hp.ne', hg.ne'] at h

def lo := f.slope D.lowerFrac
def hi := f.slope D.upperFrac

theorem sorted : lo (D := D) f ≤ hi (D := D) f :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right D.frac_range.2.1 (sub_nonneg.mpr f.bounds.gap.le))

end Pair

end
end UniformDigits.BinaryChoice
