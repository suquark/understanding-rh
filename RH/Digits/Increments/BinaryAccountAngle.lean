import RH.Geometry.Integration.Cancel
import RH.Geometry.Integration.Upper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import RH.Geometry.Width.Axis

/-! With s > 0 and u = r / s, the interval of slopes above a
has height (1 - a / sqrt (1 + a²)) / 2 in the area coordinates.
We integrate the horizontal projection by its sine primitive. -/
noncomputable section
open ArcCost Real Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical RealInnerProductSpace
namespace UniformDigits.BinaryAccount

def vertical : Plane := !₂[0,1]

theorem vert_projection : Has (fun P : Plane => max (P 1) 0) 1 := by
  have hv : ‖vertical‖ = 1 := by
    have h : ‖vertical‖ ^ 2 = 1 := by rw [plane_norm_sq]; norm_num [vertical]
    nlinarith [norm_nonneg vertical]
  have u := unit_projection vertical
  rw [hv] at u
  simpa [plane_inner, vertical] using u

theorem hor_projection : Has (fun P : Plane => max (P 0) 0) 1 := by
  simpa only [axis_inner, norm_axis] using unit_projection axis


def cone (a : ℝ) (P : Plane) : ℝ := if a*P 0 ≤ P 1 then max (P 0) 0 else 0
def height (a : ℝ) := sin (arctan a) / 2

theorem cone_price {a : ℝ} (ha : 0 ≤ a) :
    Has (cone a) (1/2-height a) := by
  let t := arctan a
  have low : 0 ≤ t := arctan_nonneg.mpr ha
  have high : t < π/2 := arctan_lt_pi_div_two a
  have two : π/2 ≤ 2*π := by linarith [pi_pos]
  have e (x : ℝ) : cone a (point 1 x) = if a*cos x ≤ sin x then max (cos x) 0 else 0 := by
    simp [cone,point]
  refine ⟨fun x => sin (min (max x t) (π/2)),{t,π/2},by fun_prop,?_,?_⟩
  · intro x hx hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    dsimp only
    rw [e]
    rcases lt_or_gt_of_ne hn.2 with h|h
    · have cx := cos_pos_of_mem_Ioo (x:=x) ⟨by linarith [hx.1,pi_pos],h⟩
      rcases lt_or_gt_of_ne hn.1 with l|l
      · have d := tan_lt_tan_of_nonneg_of_lt_pi_div_two hx.1.le high l
        rw [tan_eq_sin_div_cos x,show tan t = a from tan_arctan a,div_lt_iff₀ cx] at d
        rw [ite_eq_right (not_le.mpr d)]
        apply (hasDerivAt_const x (sin t)).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds l] with y hy
        simp [max_eq_right hy.le,min_eq_left high.le]
      · have d := tan_lt_tan_of_nonneg_of_lt_pi_div_two low h l
        rw [show tan t = a from tan_arctan a,tan_eq_sin_div_cos x,lt_div_iff₀ cx] at d
        rw [ite_eq_left d.le,max_eq_left cx.le]
        apply (hasDerivAt_sin x).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds l,gt_mem_nhds h] with y hy hy'
        simp [max_eq_left hy.le,min_eq_left hy'.le]
    · have z : (if a*cos x ≤ sin x then max (cos x) 0 else (0:ℝ)) = 0 := by
        split
        · rename_i d
          apply max_eq_right
          rcases le_total x (π + π/2) with b|b
          · exact cos_nonpos_of_pi_div_two_le_of_le h.le b
          have sn := sin_pos_of_pos_of_lt_pi (x:=2*π-x) (by linarith [hx.2]) (by linarith [pi_pos])
          rw [sin_two_pi_sub] at sn
          by_contra! c
          linarith only [d,sn,mul_nonneg ha c.le]
        · rfl
      rw [z]
      apply (hasDerivAt_const x (sin (π/2))).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with y hy
      simp [min_eq_right (hy.le.trans (le_max_left y t))]
  · dsimp only
    rw [max_eq_right low,min_eq_left high.le,max_eq_left (high.le.trans two),
      min_eq_right two,sin_pi_div_two]
    unfold height t
    ring

lemma height_bounds {a : ℝ} (ha : 0 ≤ a) : 0 ≤ height a ∧ height a ≤ a/2 := by
  rw [height, sin_arctan]
  have s : 1 ≤ √(1+a^2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg a])
  exact ⟨by positivity,div_le_div_of_nonneg_right (div_le_self ha s) (by norm_num)⟩

lemma height_top {g t : ℝ} (hg : 0 < g) (h : 1 ≤ g*t) :
    (1-g)/2 ≤ height t := by
  have ht : 0 < t := pos_of_mul_pos_right (zero_lt_one.trans_le h) hg.le
  rw [height, sin_arctan]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (le_div_iff₀ (by positivity : 0 < √(1+t^2))).mpr
  have a : √(1+t^2) ≤ 1+t := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [ht]⟩
  have b : t ≤ √(1+t^2) := Real.le_sqrt_of_sq_le (by linarith)
  linarith only [a,h,mul_le_mul_of_nonneg_left b hg.le]


/-- The horizontal coordinate contributes on the interval
2g ≤ r/s < T-1. The reflected input can be charged only for -g < r/s. -/
def wedge (g T : ℝ) : Set Plane :=
  {P | 0 < P 0 ∧ 2*g*P 0 ≤ P 1 ∧ P 1 < (T-1)*P 0}
def direction (g T : ℝ) := (wedge g T).indicator (fun P : Plane => P 0)
def front (g : ℝ) (P : Plane) := if -(g*P 0) < P 1 then max (P 0) 0 else 0
def missed (g T : ℝ) (P : Plane) := front g P - direction g T P
def span (g T : ℝ) := height (T-1) - height (2*g)

theorem direction_pieces (g T : ℝ) : Pieces (direction g T) := by
  have h := Pieces.cut_lt (-axis) (Pieces.cut_le !₂[2*g,-1] (Pieces.cut_lt !₂[-(T-1),1]
    (Pieces.line axis) (Pieces.const 0)) (Pieces.const 0)) (Pieces.const 0)
  convert h using 1
  funext P
  simp [direction,wedge,Set.indicator,plane_inner,axis,neg_mul]
  split_ifs <;> grind

theorem direction_nn (g T : ℝ) (P : Plane) : 0 ≤ direction g T P :=
  Set.indicator_nonneg (fun _ h => h.1.le) _

theorem direction_smul (g T r : ℝ) (hr : 0 < r) (P : Plane) :
    direction g T (r • P) = r * direction g T P := by
  have e : r • P ∈ wedge g T ↔ P ∈ wedge g T := by
    simp only [wedge, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul,
      mul_pos_iff_of_pos_left hr, mul_left_comm (2*g) r, mul_left_comm (T-1) r,
      mul_le_mul_iff_right₀ hr, mul_lt_mul_iff_right₀ hr]
  unfold direction Set.indicator
  simp only [e, PiLp.smul_apply, smul_eq_mul]
  split <;> simp

theorem missed_smul (g T r : ℝ) (hr : 0 < r) (P : Plane) :
    missed g T (r • P) = r * missed g T P := by
  simp only [missed, direction_smul g T r hr,front,mul_sub,PiLp.smul_apply,smul_eq_mul,
    mul_left_comm g r, ← mul_neg,mul_lt_mul_iff_right₀ hr]
  split <;> simp [mul_max_of_nonneg _ _ hr.le]

theorem missed_pieces (g T : ℝ) : Pieces (missed g T) := by
  have q : Pieces (front g) := by
    have u := Pieces.cut_lt !₂[-g,-1] ((Pieces.line axis).sup (Pieces.const 0)) (Pieces.const 0)
    convert u using 1
    funext P
    simp [front,plane_inner,axis,neg_mul]
  apply q.branch (direction_pieces g T) (· - ·)
  intro p s
  convert Pieces.pair (p-s) using 1
  funext P; rw [Pair.sub_apply]

variable {g T : ℝ}

lemma missed_nn (hg : 0 < g) (T : ℝ) (P : Plane) : 0 ≤ missed g T P := by
  rw [missed,sub_nonneg,direction,front]
  by_cases w : P ∈ wedge g T
  · rw [Set.indicator_of_mem w,ite_eq_left (by linarith only [w.2.1,mul_pos hg w.1])]
    exact le_max_left ..
  rw [Set.indicator_of_notMem w]; split <;> simp

theorem direction_area (hg : 0 < g) (ord : 2*g ≤ T-1) :
    Has (direction g T) (span g T) := by
  have eq : direction g T = fun P => cone (2*g) P - cone (T-1) P := by
    funext P
    by_cases h : 0 < P 0
    · have m := mul_le_mul_of_nonneg_right ord h.le
      simp only [direction,wedge,Set.indicator,mem_ofPred_eq,cone,max_eq_left h.le]
      split_ifs <;> grind
    · simp [direction,wedge,Set.indicator,cone,h,max_eq_right (le_of_not_gt h)]
  have p := show 0 < 2*g by positivity
  rw [eq,span,show height (T-1) - height (2*g) =
    (1/2-height (2*g)) - (1/2-height (T-1)) by ring]
  exact (cone_price p.le).sub (cone_price (p.le.trans ord))

theorem missed_area (hg : 0 < g) (ord : 2*g ≤ T-1) :
    Has (missed g T) (1/2 + height g - span g T) := by
  have front_eq : Has (front g) (1/2 + height g) := by
    have flip : Has (fun P => cone g !₂[P 0,-P 1]) (1/2-height g) := by
      have eq (x : ℝ) : !₂[point 1 x 0,-point 1 x 1] = point 1 (2*π-x) := by
        ext i; fin_cases i <;> simp [point]
      simp only [Has,eq]
      exact circle.reverse (cone_price hg.le)
    have eq : front g = fun P => max (P 0) 0 - cone g !₂[P 0,-P 1] := by
      funext P
      simp [front,cone]
      split_ifs <;> grind
    rw [eq,show 1/2+height g = 1-(1/2-height g) by ring]
    exact hor_projection.sub flip
  exact front_eq.sub (direction_area hg ord)

theorem span_lower (hg : 0 < g) (hT : 1 ≤ g*(T-1)) :
    1/2 - 3*g/2 ≤ span g T := by
  unfold span
  linarith only [height_top hg hT,(height_bounds (by positivity : 0 ≤ 2*g)).2]

end UniformDigits.BinaryAccount
