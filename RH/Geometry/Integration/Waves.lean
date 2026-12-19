module
public import RH.Geometry.Integration.Bills

@[expose] public noncomputable section
open Real Set Topology Filter
open scoped Classical
namespace ArcCost

variable {r y a d x : ℝ}

def piece (r y a x : ℝ) :=
  let t := min a (max (-a) x)
  r * sin t - y*t

@[fun_prop] lemma piece_cont (r y a : ℝ) : Continuous (piece r y a) := by
  unfold piece; fun_prop

lemma piece_der (hr : 0 < r) (ha : 0 < a) (hb : a < π) (hc : r * cos a = y)
    (hx : -π ≤ x) (hy : x ≤ π) (hn : x ≠ -a) (hm : x ≠ a) :
    HasDerivAt (piece r y a) (r * cos x - y)⁺ x := by
  rcases lt_or_gt_of_ne hn with h | h
  · have c := cos_le_cos_of_nonneg_of_le_pi ha.le (neg_le.mpr hx) (le_neg.mpr h.le)
    rw [cos_neg] at c
    rw [posPart_eq_zero.mpr (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left c hr.le).trans_eq hc))]
    apply (hasDerivAt_const x (r*sin (-a) - y*(-a))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp only [piece,max_eq_left (le_of_lt ht), min_eq_right (by linarith : -a ≤ a)]
  rcases lt_or_gt_of_ne hm with j | j
  · have c := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hb.le (abs_le.mpr ⟨h.le,j.le⟩)
    rw [cos_abs] at c
    rw [posPart_eq_self.mpr (sub_nonneg.mpr (hc.symm.le.trans (mul_le_mul_of_nonneg_left c hr.le)))]
    apply ((hasDerivAt_sin x).const_mul r |>.sub (hasDerivAt_id' x |>.const_mul y)
      |>.congr_deriv (by rw [mul_one])).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds j, lt_mem_nhds h] with t ht hu
    simp only [Pi.sub_apply,piece,max_eq_right (le_of_lt hu),min_eq_right (le_of_lt ht)]
  · have c := cos_le_cos_of_nonneg_of_le_pi ha.le hy j.le
    rw [posPart_eq_zero.mpr (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left c hr.le).trans_eq hc))]
    apply (hasDerivAt_const x (r*sin a-y*a)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds j] with t ht
    simp only [piece,min_eq_left ((le_of_lt ht).trans (le_max_right _ _))]

lemma wave (hr : 0 < r) (hy : 0 ≤ y) (hd : -π ≤ d) (he : d ≤ π) :
    Total 0 (2*π) (fun x => (r*cos (x-d)-y)⁺) (2*arc y r) := by
  by_cases h : y < r
  case neg =>
    rw [arc,ite_eq_right h,mul_zero]
    refine (Total.zero ..).congr fun x _ => ?_
    have b := mul_le_mul_of_nonneg_left (cos_le_one (x-d)) hr.le
    exact (posPart_eq_zero.mpr (sub_nonpos.mpr (by linarith only [h,b]))).symm
  let a := arccos (y/r)
  have e := (div_lt_one hr).mpr h
  have j := div_nonneg hy hr.le
  have ha : 0 < a := arccos_pos.mpr e
  have hb : a < π := arccos_lt_pi.mpr (by linarith)
  have hc : r*cos a = y := by
    rw [show a = _ from rfl,cos_arccos (by linarith) e.le]; field_simp
  have hd' : r*sin a = root r y := by
    have c := sin_nonneg_of_nonneg_of_le_pi ha.le hb.le
    have m := sin_sq_add_cos_sq a
    rw [show y = r*cos a from hc.symm,root,show r^2 - (r*cos a)^2 = (r*sin a)^2 by
      linear_combination -r^2 * m, sqrt_sq (by positivity)]
  have right : piece r y a π = arc y r := by
    rw [piece,arc,ite_eq_left h]
    simp only [min_eq_left (hb.le.trans (le_max_right _ _)), hd']
    rfl
  have left : piece r y a (-π) = -arc y r := by
    rw [piece,arc,ite_eq_left h]
    simp only [max_eq_left (neg_le_neg hb.le),min_eq_right (by linarith : -a ≤ a),
      sin_neg,mul_neg, hd']
    change _ = -(root r y - y*a)
    ring
  let P (x : ℝ) := if x ≤ π+d then piece r y a (x-d)
    else piece r y a (x-d-2*π) + 2*arc y r
  refine ⟨P,{π+d,d-a,d+a,d+2*π-a,d+2*π+a},?_,?_,?_⟩
  · apply Continuous.continuousOn
    apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    intro x hx
    change x = π+d at hx
    rw [hx, add_sub_cancel_right, show π-2*π = -π by ring,right,left]; ring
  · intro x i n
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at n
    obtain ⟨n,m,p,q,l⟩ := n
    obtain ⟨i,j⟩ := i
    rcases lt_or_gt_of_ne n with c | c
    · have k := piece_der (x:=x-d) hr ha hb hc (by linarith) (by linarith)
        (by intro e; apply m; linarith) (by intro e; apply p; linarith)
      have b := k.scomp x ((hasDerivAt_id' x).sub_const d)
      simp only [smul_eq_mul, one_mul] at b
      apply b.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds c] with z hz
      simp [P,le_of_lt hz]
    · have k := piece_der (x:=x-d-2*π) hr ha hb hc (by linarith) (by linarith)
        (by intro e; apply q; linarith) (by intro e; apply l; linarith)
      have b := (k.scomp x (((hasDerivAt_id' x).sub_const d).sub_const (2*π))).add_const (2*arc y r)
      simp only [smul_eq_mul,one_mul,cos_sub_two_pi] at b
      apply b.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds c] with z hz
      simp [P,hz.not_ge]
  · unfold P
    rw [ite_eq_left (by linarith : 0 ≤ π+d)]
    split_ifs with e
    · have : d = π := by linarith
      rw [this,show 2*π - π = π by ring,zero_sub,right,left]
      ring
    · rw [show 2*π - d - 2*π = 0-d by ring]
      ring
end ArcCost
