-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Analysis.Poles.PrimeRadius

/-! The radius limit uses neither a zero-free strip above 1/2 nor the integer estimates. -/
noncomputable section
open Disk Disk.PrimePoles Filter Set Real
open scoped ENNReal Topology
namespace Disk.PrimeRadius

def radius (α c : ℝ) : ℝ := (series α c).radius.toReal

def distances : Set ℝ := (fun z : ℂ => 1-z.re) '' {s : ℂ | Eligible s}

theorem distances_eq : distances = insert (1/2) ((fun z : ℂ => 1-z.re) ''
    {s : ℂ | riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}) := by
  ext x
  constructor
  · rintro ⟨s,hs,rfl⟩
    rcases hs with e|e
    · subst s
      exact Or.inl (by norm_num)
    · exact Or.inr ⟨s,e,rfl⟩
  · rintro (e|⟨s,hs,rfl⟩)
    · subst x
      exact ⟨1/2,Or.inl rfl,by norm_num⟩
    · exact ⟨s,Or.inr hs,rfl⟩

theorem half_member : (1:ℝ)/2 ∈ distances := by rw [distances_eq]; exact mem_insert _ _

theorem bounded : BddBelow distances := by
  refine ⟨0,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  rcases hs with e|⟨_,_,h⟩
  · subst s; norm_num
  · exact sub_nonneg.mpr h.le

theorem distance_formula {α c : ℝ} (ha : 0 < α) (hc : 0 < c) :
    IsLeast ((fun s : ℂ => ‖point α s‖) '' {s : ℂ | Eligible s}) (radius α c) ∧
      1 < radius α c ∧ radius α c ≤ 1+1/(2*α) := by
  obtain ⟨s,e,o,u,h,eq⟩ := radius_witness ha hc
  rw [radius,eq,ENNReal.toReal_ofReal (norm_nonneg _)]
  refine ⟨⟨⟨s,e,rfl⟩,?_⟩,o,u⟩
  rintro _ ⟨t,ht,rfl⟩
  rcases ht with he|⟨hz,_⟩
  · subst t
    change ‖point α s‖ ≤ ‖point α (1/2)‖
    rw [point_half ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact u
  · exact h t hz

theorem lower_estimate {α c : ℝ} (ha : 0 < α) (hc : 0 < c) :
    sInf distances - 1/(2*α) ≤ α * Real.log (radius α c) := by
  obtain ⟨⟨⟨s,hs,eq⟩,_⟩,hr,hu⟩ := distance_formula ha hc
  let r := radius α c
  let d := sInf distances
  have rr : 1 < r := hr
  have rp := zero_lt_one.trans rr
  have half : d ≤ 1/2 := csInf_le bounded half_member
  have dd : d ≤ 1-s.re := csInf_le bounded ⟨s,hs,rfl⟩
  have dr : d ≤ α*(r-1) := by
    have h : (point α s).re ≤ r := (Complex.re_le_norm _).trans eq.le
    rw [point,Complex.add_re,Complex.one_re,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re] at h
    have hh := (div_le_iff₀ ha).mp (show (1-s.re)/α ≤ r-1 by linarith only [h])
    linarith only [dd,hh]
  calc
    _ ≤ d - (r-1) := sub_le_sub_left (by change r ≤ _ at hu; linarith only [hu]) _
    _ ≤ d/r := by
      apply (le_div_iff₀ rp).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr rr.le) (sub_nonneg.mpr (show d ≤ r by linarith))]
    _ ≤ (α*(r-1))/r := div_le_div_of_nonneg_right dr rp.le
    _ = α * (1 - r⁻¹) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos rp) ha.le

theorem upper_estimate {α c : ℝ} (ha : 0 < α) (hc : 0 < c) {s : ℂ} (hs : Eligible s) :
    α * Real.log (radius α c) ≤ 1-s.re + ((1-s.re)^2+s.im^2)/(2*α) := by
  obtain ⟨hmin,hr,_⟩ := distance_formula ha hc
  have h : radius α c ≤ ‖point α s‖ := hmin.2 ⟨s,hs,rfl⟩
  have p := zero_lt_one.trans hr
  apply le_trans (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos p).trans (sub_le_sub_right h 1)) ha.le)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith only [squared ha s,sq_nonneg (α*‖point α s‖-α)]

theorem radius_distance {c : ℝ} (hc : 0 < c) :
    Tendsto (fun α : ℝ => α * Real.log (radius α c)) atTop (𝓝 (sInf distances)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    have hd : 0 < sInf distances - x := sub_pos.mpr hx
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (1/(sInf distances-x))]
      with α ha big
    have aux := (div_lt_iff₀ hd).mp big
    have small : 1/(2*α) < sInf distances - x :=
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [aux])
    exact lt_of_lt_of_le (by linarith only [small]) (lower_estimate ha hc)
  · intro x hx
    obtain ⟨_,⟨s,hs,rfl⟩,small⟩ := exists_lt_of_csInf_lt ⟨_,half_member⟩ hx
    have hd : 0 < x - (1-s.re) := sub_pos.mpr small
    let D := (1-s.re)^2 + s.im^2
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (D/(x-(1-s.re)))] with α ha big
    have aux := (div_lt_iff₀ hd).mp big
    have e : D/(2*α) < x-(1-s.re) :=
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [aux,mul_pos ha hd])
    exact lt_of_le_of_lt (upper_estimate ha hc hs) (by unfold D at e; linarith only [e])

end Disk.PrimeRadius
