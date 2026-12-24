-- Modified for the v2 source cleanup. See NOTICE.
import RH.Bounds.PrimePowers.Sensors.RampBandBase

/-!
Sample both endpoints of the rising segment. The positive part
after the crossing stays near the final sample.
-/

noncomputable section
namespace RampBand
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation

structure Shape where
  S : ℝ
  d : ℝ
  a : ℝ
  slope : 0 < a
  upper : a ≤ 1/4
  pos : 0 < d
  room : 32*d ≤ S

namespace Shape
variable (r : Shape) {ε x : ℝ}

theorem peak_pos : 0 < r.S := by linarith only [r.pos,r.room]

private theorem steep (hp : 0 < ε) (h1 : ε ≤ 1) : 2 ≤ 2/ε :=
  (le_div_iff₀ hp).mpr (by linarith only [h1])

def roof (ε : ℝ) (hp : 0 < ε) (h1 : ε ≤ 1) : Tent :=
  .straight ⟨r.a,-r.d⟩ ⟨r.a-2/ε,(2/ε)*r.S-r.d⟩ r.slope
    (sub_neg.mpr (by linarith only [r.upper,steep hp h1])) (neg_neg_of_pos r.pos)
    (by have h := mul_pos (by positivity : 0 < 2/ε) r.peak_pos
        dsimp
        linarith only [h])

theorem rise (hp : 0 < ε) (h1 : ε ≤ 1) (x : ℝ) :
    (r.roof ε hp h1).f x = r.a*x-r.d := by
  simp only [roof,Tent.f_straight,Line.mk_apply,sub_eq_add_neg]

theorem fall (hp : 0 < ε) (h1 : ε ≤ 1) (x : ℝ) :
    (r.roof ε hp h1).g x = r.a*x-r.d+(2/ε)*(r.S-x) := by
  simp only [roof,Tent.g_straight,Line.mk_apply]
  ring

theorem before (hp : 0 < ε) (h1 : ε ≤ 1) (hx : x < r.S) :
    (r.roof ε hp h1).f x < (r.roof ε hp h1).g x := by
  rw [r.rise,r.fall]
  exact lt_add_of_pos_right _ (mul_pos (by positivity) (sub_pos.mpr hx))

theorem quarter (hp : 0 < ε) (h1 : ε ≤ 1) :
    (r.roof ε hp h1).f (r.S/4) ≤ (r.roof ε hp h1).g (r.S/4) :=
  (r.before hp h1 (by linarith only [r.peak_pos] : r.S/4 < r.S)).le

theorem top (hp : 0 < ε) (h1 : ε ≤ 1) (x : ℝ) :
    (r.roof ε hp h1).W x ≤ r.a*x := by
  refine (min_le_left _ _).trans ?_
  rw [r.rise]
  exact sub_le_self _ r.pos.le

theorem peak_bound (hp : 0 < ε) (h1 : ε ≤ 1) (x : ℝ) :
    (r.roof ε hp h1).W x ≤ r.S/2/2 := by
  have upper := mul_le_mul_of_nonneg_right r.upper r.peak_pos.le
  rcases le_total x r.S with h|h
  · exact (r.top hp h1 x).trans ((mul_le_mul_of_nonneg_left h r.slope.le).trans
      (by linarith only [upper]))
  · refine (min_le_right _ _).trans (((r.roof ε hp h1).g_anti h).trans ?_)
    rw [r.fall,sub_self,mul_zero]
    linarith only [upper,r.pos]

theorem window (hp : 0 < ε) (h1 : ε ≤ 1) :
    (r.roof ε hp h1).Window r.d ((1+ε/2)*r.S) (r.S/2) := by
  have ha : 0 < 1+ε/2 := by positivity
  have hb : 1+ε/2 ≤ 3/2 := by linarith only [h1]
  have hS := mul_le_mul_of_nonneg_right hb r.peak_pos.le
  have short : r.d < r.S := by linarith only [r.pos,r.room]
  have grow := le_mul_of_one_le_left r.peak_pos.le (by linarith only [hp] : 1 ≤ 1+ε/2)
  refine ⟨r.pos,short.trans_le grow,?_,r.before hp h1 short,?_,r.peak_bound hp h1⟩
  · rw [r.rise]
    linarith only [r.pos,mul_le_mul_of_nonneg_right r.upper r.pos.le]
  · have drop : (2/ε)*(r.S-(1+ε/2)*r.S) = -r.S := by
      field_simp
      ring
    rw [r.fall,drop]
    linarith only [hS,r.pos,r.peak_pos,
      mul_le_mul_of_nonneg_right r.upper (mul_pos ha r.peak_pos).le]

end Shape

end RampBand
end
