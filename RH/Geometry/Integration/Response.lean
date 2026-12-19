module
import RH.Geometry.Integration.Slope
public import RH.Geometry.Integration.Stairs
public import RH.Geometry.Approximation.Hyperbolic
@[expose] public noncomputable section
open Real Set Topology Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open scoped Classical
namespace ArcCost

def fee (t y s : ℝ) := potential t y + (-potential t s) +
  (s-y)*(-tail t s) + (s-y)^2/2*(-axis t s)
def weight (t s : ℝ) := 2*π*s*kernel t s
variable {t s y : ℝ}

lemma weight_ok (ht : 0 < t) (hs : 0 < s) :
    0 ≤ weight t s ∧ weight t s ≤ 2/s^3 := by
  refine ⟨mul_nonneg (by positivity) (kernel_nonneg ht hs.le),?_⟩
  apply (mul_le_mul_of_nonneg_left (kernel_le ht hs) (by positivity : 0 ≤ 2*π*s)).trans_eq
  field_simp

lemma fee_der (ht : 0 < t) (hs : 0 < s) (y : ℝ) :
    HasDerivAt (fee t y) (weight t s * ((s-y)^2/2)) s := by
  have d := (hasDerivAt_id' s).sub_const y
  convert! ((((hasDerivAt_neg_potential ht hs).const_add (potential t y)).add
      (d.mul (hasDerivAt_neg_tail ht hs))).add
      (((d.fun_pow 2).div_const 2).mul (hasDerivAt_neg_axis ht hs))) using 1
  unfold weight
  ring

def decay (t x : ℝ) := exp (-(x/t))

lemma axis_decay (ht : 0 < t) (hs : 0 < s) :
    axis t s = decay t s / ((1 - decay t s)^2 * t^2) := by
  have hn : 0 < 1 - decay t s :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have hp : 0 < sinh (s/(2*t)) := SegmentEstimate.sinh_pos (by positivity)
  unfold axis
  generalize u : sinh (s / (2*t)) = y at hp ⊢
  field_simp
  rw [← u]
  unfold decay
  rw [sinh_eq,exp_neg,exp_neg,show exp (s/t) = exp (s/(2*t))^2 by
    rw [← exp_nat_mul];norm_num;ring]
  field_simp
  ring

lemma tail_decay (ht : 0 < t) (hs : 0 < s) :
    tail t s = decay t s / ((1 - decay t s)*t) := by
  have hn : 0 < 1 - decay t s :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have hp : 0 < exp (s/t)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  unfold tail
  field_simp
  unfold decay
  rw [exp_neg]
  field_simp

lemma decay_lim (ht : 0 < t) (n : ℕ) :
    Tendsto (fun x => x^n * decay t x) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x/t) atTop atTop := tendsto_id.atTop_div_const ht
  have l := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hi).const_mul (t^n)
  rw [mul_zero] at l
  apply l.congr'
  exact Eventually.of_forall fun x => by simp only [Function.comp_apply,decay,← mul_assoc,
    ← mul_pow,mul_div_cancel₀ _ ht.ne']

lemma fee_lim (ht : 0 < t) (y : ℝ) :
    Tendsto (fee t y) atTop (𝓝 (potential t y)) := by
  have z : Tendsto (decay t) atTop (𝓝 0) := by simpa using decay_lim ht 0
  have f : Tendsto (fun x => (x-y)*decay t x) atTop (𝓝 0) := by
    simpa only [pow_one,mul_zero,sub_zero,← sub_mul] using (decay_lim ht 1).sub (z.const_mul y)
  have g : Tendsto (fun x => (x-y)^2*decay t x) atTop (𝓝 0) := by
    have l := ((decay_lim ht 2).sub ((decay_lim ht 1).const_mul (2*y))).add (z.const_mul (y^2))
    simp only [mul_zero,sub_zero,add_zero] at l
    exact l.congr' (Eventually.of_forall fun x => by ring)
  have p : Tendsto (fun x => -potential t x) atTop (𝓝 0) := by
    have j := (z.const_sub 1).log (by norm_num)
    simpa [potential,decay] using j
  have a : Tendsto (fun x => (x-y)*(-tail t x)) atTop (𝓝 0) := by
    have l := (f.div ((z.const_sub 1).mul_const t) (by simpa using ht.ne')).neg
    simp only [zero_div,neg_zero] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.div_apply,tail_decay ht hx]; ring
  have b : Tendsto (fun x => (x-y)^2/2*(-axis t x)) atTop (𝓝 0) := by
    have l := ((g.div (((z.const_sub 1).pow 2).mul_const t) (by simpa using ht.ne')).div_const t).neg.div_const 2
    simp only [zero_div,neg_zero] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.div_apply,axis_decay ht hx,← div_div]; ring
  have l := (((p.const_add (potential t y)).add a).add b)
  simp only [add_zero] at l
  exact l

theorem fee_total (ht : 0 < t) (hy : 0 < y) :
    Forever (fun s => weight t s * ((s-y)⁺^2 / 2)) (potential t y) := by
  refine Forever.after hy (fee t y) (by simp [fee]) ?_ (fee_lim ht y) ?_ ?_
  · exact fun s h => (fee_der ht (hy.trans_le h) y).continuousAt.continuousWithinAt
  · intro x _ h
    simp [posPart_eq_zero.mpr (sub_nonpos.mpr h.le)]
  · intro x h
    rw [posPart_eq_self.mpr (sub_nonneg.mpr h.le)]
    exact fee_der ht (hy.trans h) y
end ArcCost
