import RH.Geometry.Approximation.Potential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparing the two input wires with the single diagonal retained at the endpoint. -/
namespace UniformDigits.BinomialRead.Wire
open Real Set OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
noncomputable section

def phi (x : ℝ) : ℝ := log x + x - log (exp x - 1)
def slope (x : ℝ) : ℝ := x⁻¹ - (exp x - 1)⁻¹
def second (x : ℝ) : ℝ := -1 / x^2 - (-exp x / (exp x - 1)^2)

lemma expp {x : ℝ} (hx : 0 < x) : 0 < exp x - 1 :=
  sub_pos.mpr (one_lt_exp_iff.mpr hx)

lemma price_eq {x : ℝ} (hx : 0 < x) :
    phi x = log x - log (1 - exp (-x)) := by
  rw [exp_neg, show 1 - (exp x)⁻¹ = (exp x - 1) / exp x by
    field_simp, log_div (expp hx).ne' (exp_pos x).ne', log_exp, phi]
  ring

lemma deriv_phi {x : ℝ} (hx : 0 < x) : HasDerivAt phi (slope x) x := by
  have h := ((hasDerivAt_log hx.ne').add (hasDerivAt_id' x)).sub
    (((hasDerivAt_exp x).sub_const 1).log (expp hx).ne')
  dsimp [phi,slope] at *
  convert h using 1
  · rfl
  have hp := expp hx
  field_simp
  ring

lemma deriv_slope {x : ℝ} (hx : 0 < x) : HasDerivAt slope (second x) x :=
  ((hasDerivAt_id' x).fun_inv hx.ne').sub (((hasDerivAt_exp x).sub_const 1).fun_inv (expp hx).ne')

lemma phi_cont : ContinuousOn phi (Ioi 0) :=
  fun _ hx => (deriv_phi hx).continuousAt.continuousWithinAt

lemma phi_mono : MonotoneOn phi (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ)) phi_cont
    (fun _ hx => (deriv_phi (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(deriv_phi hx').deriv, slope, sub_nonneg]
  simpa [one_div] using one_div_le_one_div_of_le hx'
    (show x ≤ exp x - 1 by linarith only [add_one_le_exp x])

lemma second_le {x : ℝ} (hx : 0 < x) : second x ≤ 0 := by
  have q := exp_pos (x/2)
  have hs := self_le_sinh_iff.mpr (show 0 ≤ x/2 by positivity)
  rw [sinh_eq, exp_neg] at hs
  have hp := expp hx
  have ee : exp x = exp (x/2) * exp (x/2) := by
    rw [← exp_add, add_halves]
  have hl : x * exp (x/2) ≤ exp x - 1 := by
    rw [ee]
    nlinarith [mul_le_mul_of_nonneg_right hs q.le, mul_inv_cancel₀ q.ne']
  have hh := pow_le_pow_left₀ (mul_pos hx q).le hl 2
  rw [mul_pow, sq (exp _), ← ee] at hh
  unfold second
  field_simp
  linarith only [hh]

lemma phi_concave : ConcaveOn ℝ (Ioi 0) phi :=
  concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioi (0:ℝ)) phi_cont
    (fun _ hx => (deriv_phi (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => (deriv_slope (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => second_le (interior_subset hx))

-- A length d and a combined charge t give the wire price below.
def wire (κ d t : ℝ) := d * potential κ (t/d)

lemma decompose {κ d t : ℝ} (hk : 0 < κ) (hd : 0 < d) (ht : 0 < t) :
    wire κ d t = d * (phi (t/d/κ) - log (t/d/κ)) := by
  rw [price_eq (by positivity : 0 < t/d/κ)]
  unfold wire potential
  ring

lemma jensen {u v x y : ℝ} (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y) :
    u * phi x + v * phi y ≤ (u+v) * phi ((u*x + v*y)/(u+v)) := by
  have h := add_pos hu hv
  have hsum : u/(u+v) + v/(u+v) = 1 := by rw [← add_div,div_self h.ne']
  have hm := phi_concave.2 (show x ∈ Ioi 0 from hx) (show y ∈ Ioi 0 from hy)
    (div_pos hu h).le (div_pos hv h).le hsum
  simp only [smul_eq_mul] at hm
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,← add_div,div_mul_eq_mul_div,
      div_mul_eq_mul_div,← add_div] at hm
  exact (div_le_iff₀' h).mp hm

lemma imbalance {h v : ℝ} (hv : 0 ≤ v) (hh : v < h) :
    (h+v)*(log (h+v)-log h) + (h-v)*(log (h-v)-log h) ≤ 2*v^2/h := by
  have hp := lt_of_le_of_lt hv hh
  have up := add_pos_of_pos_of_nonneg hp hv
  have dn := sub_pos.mpr hh
  rw [← log_div up.ne' hp.ne', ← log_div dn.ne' hp.ne']
  calc
    _ ≤ (h+v)*((h+v)/h-1)+(h-v)*((h-v)/h-1) :=
      add_le_add (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos up hp)) up.le)
        (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos dn hp)) dn.le)
    _ = _ := by field_simp; ring

private lemma wire_gap {κ u v a b t : ℝ}
    (hk : 0 < κ) (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) (ht : a+b ≤ t) :
    wire κ u a + wire κ v b - wire κ (u+v) t ≤
      (u+v)*(log t-log (u+v)) - u*(log a-log u) - v*(log b-log v) := by
  have ht' : 0<t := (add_pos ha hb).trans_le ht
  have h := jensen hu hv (show 0 < a/u/κ by positivity) (show 0 < b/v/κ by positivity)
  rw [show (u*(a/u/κ)+v*(b/v/κ))/(u+v) = (a+b)/(u+v)/κ by field_simp] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (phi_mono
    (by simp only [Set.mem_Ioi];positivity : (a+b)/(u+v)/κ ∈ Ioi 0)
    (by simp only [Set.mem_Ioi];positivity : t/(u+v)/κ ∈ Ioi 0)
    (by gcongr)) (add_pos hu hv).le)
  rw [decompose hk hu ha, decompose hk hv hb, decompose hk (add_pos hu hv) ht',
      log_div (by positivity : a/u ≠ 0) hk.ne',log_div (by positivity : b/v ≠ 0) hk.ne',
      log_div (by positivity : t/(u+v) ≠ 0) hk.ne',log_div ha.ne' hu.ne',
      log_div hb.ne' hv.ne',log_div ht'.ne' (add_pos hu hv).ne']
  linarith only [h']

def kept (κ h r : ℝ) := 2*h * potential κ r

/-- The two indices generated at the centre are compared directly with
the wire at the right endpoint, at the same finite value of κ. -/
theorem auxiliary {κ h v l r : ℝ} (hk : 0 < κ) (hv : 0 ≤ v) (hh : v < h)
    (hl : 0 < l) (hlr : l ≤ r) :
    wire κ (h+v) (h*l) + wire κ (h-v) (h*r) - kept κ h r
      ≤ (h+v)*log (r/l) + 2*v^2/h := by
  have hp := hv.trans_lt hh
  have hr := hl.trans_le hlr
  have h0 := mul_le_mul_of_nonneg_left hlr hp.le
  have H := wire_gap hk (add_pos_of_pos_of_nonneg hp hv) (sub_pos.mpr hh)
    (mul_pos hp hl) (mul_pos hp hr) (show h*l+h*r ≤ 2*h*r by linarith)
  rw [show h+v+(h-v)=2*h by ring, log_mul (by positivity : 2*h ≠ 0) hr.ne',
      log_mul hp.ne' hl.ne', log_mul hp.ne' hr.ne',
      show wire κ (2*h) (2*h*r) = kept κ h r by
        rw [wire,kept,mul_div_cancel_left₀ _ (by positivity)]] at H
  rw [log_div hr.ne' hl.ne']
  linarith only [H,imbalance hv hh]


end
end UniformDigits.BinomialRead.Wire
