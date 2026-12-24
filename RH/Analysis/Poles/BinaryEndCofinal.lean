import RH.Primes.Tests.BinaryEndInteger
import RH.Analysis.PrimeCounts.BinaryMomentLength
import RH.Analysis.Poles.BinaryPeaksExact
import RH.Analysis.Poles.NearestRH

/-! Apply the eventual integer inequalities at the coefficient
degrees used by the nearest-pole estimate. -/

open Filter Real MeasureTheory
open scoped ComplexConjugate Topology
namespace Disk.Binary
open Disk.PrimePoles Disk.PrimeRadius

theorem blocks_of_integer (run : IntegerCriterion) {J : ℕ} (hJ : 100000 ≤ J)
    {α κ : ℝ} (hα : 36 ≤ α * (primeDelta J)^2)
    (less : κ < (J:ℝ)/(2*J+100)) : ∀ᶠ t : ℕ in atTop, BlockAt J α κ t := by
  have ha : 0 < α := by
    by_contra! nonpos
    linarith [mul_nonpos_of_nonpos_of_nonneg nonpos (sq_nonneg (primeDelta J))]
  filter_upwards [run J hJ,eventually_ge_atTop ⌈α⌉₊,exponential_majorant less,
    (T_tendsto J).eventually_ge_atTop 0,blockSize_large 2] with t ok ht loss hT hr
  let k := ⌊α*T J t⌋₊
  have low := (Nat.le_ceil α).trans (show (⌈α⌉₊:ℝ) ≤ t by exact_mod_cast ht)
  have room : 2*C₀*blockSize t ≤ t := by
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)).trans (blockSize_room t)
  have hk : |(k:ℝ)-α*T J t| ≤ 1 := by
    unfold k
    exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (α*T J t)],
      by linarith [Nat.floor_le (mul_nonneg ha.le hT)]⟩
  obtain ⟨_,s,_,_,_,_,sp,hs,h⟩ := degree_block_at hα low hk (by omega) room (checkScale_sound hJ ok)
  exact ⟨s,sp,hs,fun j => (h j).trans ((div_le_div_of_nonneg_right
    (by linarith : 32*log (m J t)+2 ≤ 32*log (m J t)+3) (by positivity)).trans loss)⟩

theorem integer_pole_bound (run : IntegerCriterion) {J : ℕ} (hJ : 100000 ≤ J)
    {α R : ℝ} {a : ℂ} (hα : 36 ≤ α * (primeDelta J)^2)
    (pole : PrimePoles.Pair α a R) : (J:ℝ)/(2*J+100) ≤ α * log ‖a‖ := by
  have hd : primeDelta J ^ 2 ≤ 1 := by
    unfold primeDelta
    apply pow_le_one₀ (by positivity)
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) J])
  have h4 : 4 ≤ α := by linarith [mul_le_mul_of_nonneg_left hd pole.positive.le]
  by_contra! h
  obtain ⟨κ,low,high⟩ := exists_between h
  exact low.not_ge (pole_bound_block (blocks_of_integer run hJ hα high).frequently h4 pole)

private noncomputable def target (J : ℕ) (α : ℝ) := Real.exp (((J:ℝ)/(2*J+100))/α)

private theorem positive {J : ℕ} {α : ℝ} (h : 36 ≤ α*(primeDelta J)^2) : 0 < α := by
  by_contra! nonpos
  linarith [mul_nonpos_of_nonpos_of_nonneg nonpos (sq_nonneg (primeDelta J))]

private theorem target_le {J : ℕ} {α : ℝ} (h : 36 ≤ α*(primeDelta J)^2) :
    target J α ≤ 1 + 1/(2*α) := by
  have hp := positive h
  have hbig : 36 * (4*(J:ℝ)+200)^2 ≤ α := by
    unfold primeDelta at h
    field_simp at h
    exact h
  have aux : (J:ℝ) ≤ 100*α := by nlinarith [Nat.cast_nonneg (α:=ℝ) J]
  have pp : 0 < 1 + 1 / (2*α) := by positivity
  apply (Real.le_log_iff_exp_le pp).mp
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos pp)
  rw [show 1 - (1+1/(2*α))⁻¹ = 1/(2*α+1) by field_simp; ring]
  field_simp
  linarith only [aux]

private theorem pair_lower (run : IntegerCriterion) {J : ℕ} (hJ : 100000 ≤ J)
    {α : ℝ} (h : 36 ≤ α*(primeDelta J)^2) {a : ℂ} {R : ℝ}
    (p : Pair α a R) : target J α ≤ ‖a‖ := by
  have b := integer_pole_bound run hJ h p
  rw [target, ← Real.le_log_iff_exp_le (zero_lt_one.trans p.outer), div_le_iff₀ p.positive,
    mul_comm _ α]
  exact b

/-- Choose the rightmost conjugate pair on the first pole circle.
The parameter α is held fixed throughout. -/
private theorem point_lower (run : IntegerCriterion) {J : ℕ} (hJ : 100000 ≤ J)
    {α : ℝ} (h : 36 ≤ α*(primeDelta J)^2) {s : ℂ} (zero : riemannZeta s = 0) :
    target J α ≤ ‖point α s‖ := by
  classical
  by_contra! small
  have hp := positive h
  have first := small.trans_le (target_le h)
  have hw : 1 + 1 / (2 * α) ≤ 1 + 1 / α :=
    add_le_add_right (one_div_le_one_div_of_le hp (by linarith)) _
  obtain ⟨Z,mem⟩ := bounded_zeros (2*α+4)
  let Y := Z.image (point α)
  have all {z : ℂ} (bound : ‖z‖ ≤ 1 + 1/α)
      (root : riemannZeta (arg α z) = 0) : z ∈ Y := by
    exact Finset.mem_image.mpr
      ⟨arg α z,(mem _).mpr ⟨disk_bound hp (by linarith) bound,root⟩,recover hp z⟩
  have hs : point α s ∈ Y := all (first.le.trans hw) (by unfold arg; rw [restore hp]; exact zero)
  have true_zero {z : ℂ} (hz : z ∈ Y) : riemannZeta (arg α z) = 0 := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    unfold arg
    rw [restore hp]
    exact ((mem v).mp hv).2
  obtain ⟨b,hb,minimal⟩ := Y.exists_min_image (fun z => ‖z‖) ⟨_,hs⟩
  obtain ⟨R,hbR,hr,gap⟩ := radius_gap Y (fun z => ‖z‖) ((minimal _ hs).trans_lt first)
  let S := Y.filter (fun z => ‖z‖ ≤ R)
  have cover (z : ℂ) (hz : ‖z‖ ≤ R) (root : riemannZeta (arg α z) = 0) : z ∈ S :=
    Finset.mem_filter.mpr ⟨all (hz.trans (hr.le.trans hw)) root,hz⟩
  have norm (z : ℂ) (hz : z ∈ S) : ‖z‖ = ‖b‖ := by
    obtain ⟨m,r⟩ := Finset.mem_filter.mp hz
    exact (gap z m r).antisymm (minimal z m)
  obtain ⟨v,hv,right⟩ := S.exists_max_image Complex.re ⟨b,Finset.mem_filter.mpr ⟨hb,hbR.le⟩⟩
  have hr' (z : ℂ) (hz : z ∈ S) := (norm z hz).trans_lt hbR
  have paired (z : ℂ) (hz : z ∈ S) : conj z ∈ S := by
    apply cover _ (by simpa using (hr' z hz).le)
    rw [show arg α (conj z) = conj (arg α z) by simp [arg],
      riemannZeta_conj,true_zero (Finset.mem_filter.mp hz).1,map_zero]
  have pick : ∃ a ∈ S, 0 < a.im ∧ a.re = v.re := by
    have hz := true_zero (Finset.mem_filter.mp hv).1
    rcases lt_or_gt_of_ne (inside_zero hp (((hr' _ hv).trans hr).trans_le hw) hz).2 with h|h
    · exact ⟨conj v,paired _ hv,by simpa,by simp⟩
    · exact ⟨v,hv,h,rfl⟩
  obtain ⟨a,ha,hi,eq⟩ := pick
  have hz := true_zero (Finset.mem_filter.mp ha).1
  have high := (inside_zero hp (((hr' _ ha).trans hr).trans_le hw) hz).1
  have same (z : ℂ) (hz : z ∈ S) := (norm z hz).trans (norm a ha).symm
  have smaller (z : ℂ) (hz : z ∈ S) (n : z ≠ a) (nc : z ≠ conj a) : z.re < a.re := by
    apply lt_of_le_of_ne ((right _ hz).trans_eq eq.symm)
    exact fun e => (equal_pair (same z hz) e).elim n nc
  have pair : Pair α a R := ⟨hp,high.trans_le (Complex.re_le_norm _),hr' a ha,hr,hi,high,hz,
    S,ha,paired a ha,same,smaller,cover⟩
  exact small.not_ge ((pair_lower run hJ h pair).trans ((norm a ha).trans_le (minimal _ hs)))


/-- The all-scale exponent is a bound on the radius of the actual centered series. -/
theorem radius_bound (run : IntegerCriterion) {J : ℕ} (hJ : 100000 ≤ J)
    {α : ℝ} (h : 36 ≤ α*(primeDelta J)^2) :
    (J:ℝ)/(2*J+100) ≤ α * Real.log (radius α (Real.log 2)) := by
  have ha := positive h
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨⟨⟨s,hs,eq⟩,_⟩,outer,_⟩ := distance_formula ha hc
  rw [mul_comm α,← div_le_iff₀ ha, Real.le_log_iff_exp_le (zero_lt_one.trans outer),← eq]
  change target J α ≤ ‖point α s‖
  rcases hs with e|⟨zero,_⟩
  · subst s
    rw [point_half ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact target_le h
  · exact point_lower run hJ h zero

private theorem no_right (run : IntegerCriterion) {s : ℂ} (hs : riemannZeta s = 0) : s.re ≤ 1/2 := by
  by_contra! hx
  obtain ⟨J,hJ,less⟩ := choose_J hx
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (J:ℝ)/(2*J+100) ≤ sInf distances := by
    apply ge_of_tendsto (radius_distance hc)
    have pos : 0 < primeDelta J := by unfold primeDelta; positivity
    filter_upwards [eventually_ge_atTop (36/(primeDelta J)^2)] with α ha
    exact radius_bound run hJ ((div_le_iff₀ (sq_pos_of_pos pos)).mp ha)
  have right : s.re < 1 := lt_of_not_ge fun hi => riemannZeta_ne_zero_of_one_le_re hi hs
  have member : 1-s.re ∈ distances := ⟨s,Or.inr ⟨hs,by linarith,right⟩,rfl⟩
  exact less.not_ge (h.trans (csInf_le bounded member))

theorem rh_of_integer (h : IntegerCriterion) : RiemannHypothesis := by
  intro s hs nt h1
  apply (no_right h hs).antisymm
  have h' := no_right h (reflected hs nt h1)
  rw [Complex.sub_re,Complex.one_re] at h'
  linarith only [h']

end Disk.Binary
