import RH.Geometry.Width.Width

/-! A direction pays for at most one of the omitted packets. The secants
of two absolute projection costs give the joint bound with coefficient one. -/
namespace UniformDigits.BinaryChoice.Omitted
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Cell ArcCost
open scoped RealInnerProductSpace
noncomputable section

private def length (t : ℝ) := Real.sqrt (t^2+1)
private theorem square (t : ℝ) : length t ^ 2 = t^2+1 :=
  Real.sq_sqrt (by positivity)
private theorem one_le (t : ℝ) : 1 ≤ length t := by
  have hn : 0 ≤ length t := Real.sqrt_nonneg _
  nlinarith only [square t,hn,sq_nonneg t]

private def F (t : ℝ) (P : Plane) := max (t*|P 0|-|P 1|) 0
private def G (t : ℝ) (P : Plane) := max (|P 1|-t*|P 0|) 0

private theorem eval {t : ℝ} (ht : 0 ≤ t) :
    Has (F t) (2*(length t-1)) ∧ Has (G t) (2*(length t-t)) := by
  let x : Plane := !₂[t,0]
  let y : Plane := !₂[0,1]
  have nx : ‖x‖ = t := by
    apply (sq_eq_sq₀ (norm_nonneg _) ht).mp
    rw [plane_norm_sq]
    simp [x]
  have ny : ‖y‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [plane_norm_sq]
    simp [y]
  have na : ‖x+y‖ = length t := by
    apply (sq_eq_sq₀ (norm_nonneg _) (zero_le_one.trans (one_le t))).mp
    rw [plane_norm_sq,square]
    simp [x,y]
  have ns : ‖x-y‖ = length t := by
    apply (sq_eq_sq₀ (norm_nonneg _) (zero_le_one.trans (one_le t))).mp
    rw [plane_norm_sq,square]
    simp [x,y]
  have fx : F t = angularExcess y x := by
    funext P
    rw [angularExcess_eq]
    simp [F,plane_inner,x,y,abs_mul,abs_of_nonneg ht]
  have gx : G t = angularExcess x y := by
    funext P
    rw [angularExcess_eq]
    simp [G,plane_inner,x,y,abs_mul,abs_of_nonneg ht]
  rw [fx,gx]
  constructor
  · convert angularExcess_eval y x using 1
    rw [add_comm y x,norm_sub_rev,na,ns,ny]
    ring
  · convert angularExcess_eval x y using 1
    rw [na,ns,nx]
    ring

private theorem middle_cost {g : ℝ} (hg : 0 < g) :
    ∃ t : ℝ, g < t ∧ 1/(t-g)*(2*(length t-1)-2*(length g-1)) ≤ 2*g := by
  let t := g*length g
  have high : 1 < length g := by nlinarith only [one_le g,square g,sq_pos_of_pos hg]
  have ht : g < t := lt_mul_of_one_lt_right hg high
  have h : t+g ≤ g*(length t+length g) := by
    dsimp [t]
    linarith only [mul_le_mul_of_nonneg_left (one_le (g*length g)) hg.le]
  have bound : length t-length g ≤ g*(t-g) := by
    apply le_of_mul_le_mul_right _ (by linarith only [one_le t,one_le g] : 0 < length t + length g)
    nlinarith only [square t,square g,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht.le)]
  refine ⟨t,ht,?_⟩
  rw [one_div,inv_mul_le_iff₀ (sub_pos.mpr ht)]
  linarith only [bound]

private theorem tail_cost {W : ℝ} (hw : 0 < W) :
    2/W*(2*(length (W/2)-W/2)-2*(length W-W)) ≤ 2/W^2 := by
  have rat (t : ℝ) (ht : 0 < t) : length t - t = 1/(length t + t) := by
    rw [eq_div_iff (by linarith only [one_le t,ht] : length t + t ≠ 0)]
    nlinarith only [square t]
  have first : length W ≤ 2*length (W/2) :=
    le_of_sq_le_sq (by nlinarith only [square W,square (W/2)])
      (by linarith only [one_le (W/2)])
  have second : W ≤ length W := le_of_sq_le_sq (by linarith only [square W])
    (zero_le_one.trans (one_le W))
  have diff : length (W/2)-W/2 ≤ 2*(length W-W) := by
    rw [rat _ (half_pos hw),rat _ hw,←mul_div_assoc,mul_one]
    rw [div_le_div_iff₀ (by linarith only [one_le (W/2),hw]) (by linarith only [one_le W,hw])]
    linarith only [first]
  have last : 2*(length W-W) ≤ 1/W := by
    rw [rat _ hw,←mul_div_assoc,mul_one,
      div_le_div_iff₀ (by linarith only [one_le W,hw]) hw]
    linarith only [second]
  refine (mul_le_mul_of_nonneg_left (show 2*(length (W/2)-W/2)-2*(length W-W) ≤ 1/W
    by linarith only [diff,last]) (by positivity : 0 ≤ 2/W)).trans_eq ?_
  ring

private theorem secant {g W : ℝ} {f : Plane → ℝ} {c : ℝ}
    (hg : 0 < g) (hw : 0 < W) (m : Has f c)
    (cap : ∀ P, f P ≤ max (P 0) 0)
    (mid : ∀ P, 0 < P 0 → g*P 0 < |P 1| → |P 1| < W*P 0 → f P ≤ 0) :
    c ≤ g + 1/W^2 := by
  obtain ⟨t,ht,cost⟩ := middle_cost hg
  have h := ((eval (hg.trans ht).le).1.sub (eval hg.le).1).scale (1/(t-g))
  have k := ((eval (half_pos hw).le).2.sub (eval hw.le).2).scale (2/W)
  have cover (P : Plane) :
      f P + f (-P) ≤ 1/(t-g)*(F t P - F g P) + 2/W*(G (W/2) P - G W P) := by
    have total : f P + f (-P) ≤ |P 0| := by
      have a := cap P
      have b := cap (-P)
      rw [PiLp.neg_apply] at b
      rcases le_total (P 0) 0 with sign|sign
      · rw [max_eq_right sign] at a
        rw [max_eq_left (neg_nonneg.mpr sign)] at b
        rw [abs_of_nonpos sign]
        linarith only [a,b]
      rw [max_eq_left sign] at a
      rw [max_eq_right (neg_nonpos.mpr sign)] at b
      rw [abs_of_nonneg sign]
      linarith only [a,b]
    have gt := sub_pos.mpr ht
    have fg := mul_le_mul_of_nonneg_right ht.le (abs_nonneg (P 0))
    have gw := mul_le_mul_of_nonneg_right (half_le_self hw.le) (abs_nonneg (P 0))
    have a : 0 ≤ 1/(t-g)*(F t P - F g P) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (max_le_max (sub_le_sub fg le_rfl) le_rfl))
    have b : 0 ≤ 2/W*(G (W/2) P - G W P) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (max_le_max (sub_le_sub le_rfl gw) le_rfl))
    rcases le_or_gt |P 1| (g*|P 0|) with y|y
    · have hit : 1/(t-g)*(F t P - F g P) = |P 0| := by
        unfold F
        rw [max_eq_left (sub_nonneg.mpr (y.trans fg)),max_eq_left (sub_nonneg.mpr y),
          sub_sub_sub_cancel_right,←sub_mul,one_div,inv_mul_cancel_left₀ gt.ne']
      exact total.trans (hit.ge.trans (le_add_of_nonneg_right b))
    rcases le_or_gt (W*|P 0|) |P 1| with z|z
    · have hit : 2/W*(G (W/2) P - G W P) = |P 0| := by
        unfold G
        rw [max_eq_left (sub_nonneg.mpr (gw.trans z)),max_eq_left (sub_nonneg.mpr z)]
        field_simp
        ring
      exact total.trans (hit.ge.trans (le_add_of_nonneg_left a))
    have off (Q : Plane) (lo : g*|Q 0| < |Q 1|) (hi : |Q 1| < W*|Q 0|) : f Q ≤ 0 := by
      rcases le_or_gt (Q 0) 0 with back|front
      · exact (cap Q).trans_eq (max_eq_right back)
      rw [abs_of_pos front] at lo hi
      exact mid Q front lo hi
    exact (add_nonpos (off P y z) (off (-P) (by simpa using y) (by simpa using z))).trans
      (add_nonneg a b)
  have all := (m.add m.antipode).compare (h.add k) cover
  linarith only [all,cost,tail_cost hw,show 2/W^2 = 2*(1/W^2) by ring]

private def extra (K : Cell) (P : Plane) := (K ⊔ seg axis).support P - K.support P

private lemma free {K : Cell} {P : Plane} (h : P 0 ≤ K.support P) : extra K P = 0 := by
  simp only [extra,support_sup,PL.sup_apply,support_seg,axis_inner,
    max_eq_left (max_le h (K.support_nonneg_apply P)),sub_self]

private lemma bounded (K : Cell) (P : Plane) : extra K P ≤ max (P 0) 0 := by
  simp only [extra,support_sup,PL.sup_apply,support_seg,axis_inner]
  exact sub_le_iff_le_add'.mpr (max_le (le_add_of_nonneg_right (le_max_right ..))
    (le_add_of_nonneg_left (K.support_nonneg_apply P)))

/-- The possible loss occupies disjoint sectors. Sum before integrating. -/
theorem joint {I : Type} {g W : ℝ} (hg : 0 < g) (hw : 0 < W)
    (S : Finset I) (K : I → Cell)
    (hc : ∀ i ∈ S, ∀ P : Plane, 0 < P 0 → g * P 0 < |P 1| → |P 1| < W * P 0 →
      P 0 ≤ (K i).support P)
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ P : Plane,
      P 0 ≤ (K i).support P ∨ P 0 ≤ (K j).support P) :
    ∑ i ∈ S, ((K i ⊔ Cell.seg axis).width - (K i).width) ≤ g + 1/W^2 := by
  classical
  have all (T : Finset I) : Has (fun P => ∑ i ∈ T, extra (K i) P)
      (∑ i ∈ T, ((K i ⊔ Cell.seg axis).width - (K i).width)) := by
    induction T using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Has.zero
    | insert i T hi ih =>
      simp only [Finset.sum_insert hi]
      exact (((K i ⊔ seg axis).angular_eval.sub (K i).angular_eval)).add ih
  refine secant hg hw (all S) ?_ ?_
  · intro P
    by_cases ok : ∀ i ∈ S, P 0 ≤ (K i).support P
    · rw [Finset.sum_eq_zero (fun i hi => free (ok i hi))]
      exact le_max_right ..
    push Not at ok
    obtain ⟨i,hi,low⟩ := ok
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact bounded _ _
    exact fun j hj ne => free ((apart i hi j hj ne.symm P).resolve_left low.not_ge)
  intro P a b c
  exact (Finset.sum_eq_zero (fun i hi => free (hc i hi P a b c))).le

end
end UniformDigits.BinaryChoice.Omitted
