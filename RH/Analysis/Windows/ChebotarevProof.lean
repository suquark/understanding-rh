module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import all RH.Analysis.Windows.FourierTest
public import RH.Analysis.Windows.Dirichlet
public import RH.Tensor.Scalars.Value
public import RH.Primes.Bands.Band
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# A direct lower bound in a fixed log window

Take the Laplace transform of the sliding mass itself. The interval multiplier
has value h at zero, so subtract h on the positive half-line.
A visit to a slightly shorter window then gives the required lower bound.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter Real MeasureTheory
open scoped Topology
open WindowTest
open Tauberian

namespace ChebAux

variable {w : Nat.Primes → ℝ} {a b t s h : ℝ} {d : ℕ} {r : ℂ → ℂ}

/-- The log window (t − h, t], sampled on a finite set of primes. -/
def seen (S : Finset Nat.Primes) (h t : ℝ) :=
  S.filter fun p => log p.val ≤ t ∧ t < log p.val + h

def cut (w : Nat.Primes → ℝ) (h : ℝ) (S : Finset Nat.Primes) (t : ℝ) :=
  (∑ p ∈ seen S h t, w p) - if 0 ≤ t then h else 0

def offset (w : Nat.Primes → ℝ) (h t : ℝ) := cut w h (primes ⌊exp t⌋₊) t

lemma before {p : Nat.Primes} : p ∈ primes ⌊exp t⌋₊ ↔ log p.val ≤ t := by
  rw [mem_primes, Nat.le_floor_iff (exp_pos t).le,
    log_le_iff_le_exp (Nat.cast_pos.mpr p.prop.pos)]

lemma cut_stable (t : ℝ) : ∀ᶠ S in atTop, cut w h S t = offset w h t := by
  filter_upwards [eventually_ge_atTop (primes ⌊exp t⌋₊)] with S hS
  have h₀ : seen S h t = seen (primes ⌊exp t⌋₊) h t := by
    ext p
    simp only [seen, Finset.mem_filter]
    exact ⟨fun h => ⟨before.mpr h.2.1,h.2⟩,fun h => ⟨hS h.1,h.2⟩⟩
  simp only [offset,cut,h₀]

lemma cut_meas (S : Finset Nat.Primes) : Measurable (cut w h S) := by
  unfold cut
  simp only [seen,Finset.sum_filter]
  exact (Finset.measurable_sum _ fun p _ =>
    Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)) measurable_const measurable_const).sub
    (Measurable.ite measurableSet_Ici measurable_const measurable_const)

lemma cut_neg {t : ℝ} (ht : t < 0) (S) : cut w h S t = 0 := by
  have he : seen S h t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
    ht.not_ge ((log_nn p).trans (Finset.mem_filter.mp hp).2.1)
  simp [cut,he,ht.not_ge]

/-- A unit Chebyshev bound suffices even for all finite truncations. -/
lemma cut_bound (hw : PrimeAnalytic w r d) (hh : 0 < h) (S) (t : ℝ) :
    |cut (fun p => d * w p) h S t| ≤ d * (log 4 * exp h) + h := by
  have hsub : seen S h t ⊆ primes ⌊exp t⌋₊ :=
    fun _ hp => before.mpr (Finset.mem_filter.mp hp).2.1
  have hs : exp (t-h) * (∑ p ∈ seen S h t, w p) ≤ log 4 * exp t := calc
    _ ≤ ∑ p ∈ seen S h t, log p.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp0 : 0 < (p.val:ℝ) := Nat.cast_pos.mpr p.property.pos
      have hl := (Finset.mem_filter.mp hp).2.2
      exact (mul_le_mul_of_nonneg_right ((exp_le_exp.mpr (by linarith : t-h ≤ log p.val)).trans_eq
        (exp_log hp0)) (hw.nonneg p)).trans ((le_div_iff₀' hp0).mp (hw.le p))
    _ ≤ ∑ p ∈ primes ⌊exp t⌋₊, log p.val :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => log_nn p)
    _ ≤ _ := by rw [← cheb_eq];exact Chebyshev.theta_le_log4_mul_x (exp_pos t).le
  have hu : (∑ p ∈ seen S h t, w p) ≤ log 4 * exp h := by
    apply (mul_le_mul_iff_right₀ (exp_pos (t-h))).mp
    rw [mul_left_comm,← exp_add, sub_add_cancel]
    exact hs
  rw [cut,← Finset.mul_sum]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun p _ => hw.nonneg p))]
    exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
  · split <;> simp [abs_of_pos hh,hh.le]

/-- The transform of the box is the divided difference of this numerator. -/
def pulse (h : ℝ) (s : ℂ) := 1 - Complex.exp (-s * h)
def box (h : ℝ) := dslope (pulse h) 0

lemma box_zero : box h 0 = h := by
  have h₀ : HasDerivAt (pulse h) (h:ℂ) 0 := by
    unfold pulse
    simpa using (((hasDerivAt_id' (0:ℂ)).neg.mul_const (h:ℂ)).cexp.const_sub 1)
  rw [box, dslope_same, h₀.deriv]

lemma box_eq {z : ℂ} (hz : z ≠ 0) : box h z = (1 - Complex.exp (-z * h)) / z := by
  rw [box,dslope_of_ne _ hz,slope_def_field]
  simp [pulse]

lemma diff_slope {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ (dslope f 0) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)

lemma cut_integral (hh : 0 < h) (S : Finset Nat.Primes) {z : ℂ} (hz : 0 < z.re) :
    ∫ t : ℝ, Complex.exp (-z*t) * cut w h S t =
      (∑ p ∈ S, (w p:ℂ) * Complex.exp (-z * log p.val)) * box h z - h / z := by
  let g (p : Nat.Primes) (t : ℝ) :=
    (w p:ℂ) * (ray z (log p.val) t - ray z (log p.val + h) t)
  have ig p : Integrable (g p) := ((ray_int hz _).sub (ray_int hz _)).const_mul _
  have he (t : ℝ) : Complex.exp (-z*t) * cut w h S t =
      (∑ p ∈ S, g p t) - (h:ℂ)*ray z 0 t := by
    rw [cut,seen,Finset.sum_filter,Complex.ofReal_sub,mul_sub,Complex.ofReal_sum,Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      rcases le_or_gt (log p.val) t with h₁|h₁
      · by_cases h₂ : t < log p.val + h
        · simp [g,ray,h₁,h₂,h₂.not_ge,mul_comm]
        · simp [g,ray,h₁,h₂,not_lt.mp h₂]
      · have h₂ : t < log p.val + h := by linarith
        simp [g,ray,h₁.not_ge,h₂.not_ge]
    · by_cases ht : 0 ≤ t <;> simp [ray,ht,mul_comm]
  simp_rw [he]
  rw [integral_sub (integrable_finsetSum _ (fun _ _ => ig _)) ((ray_int hz _).const_mul _),
    integral_finsetSum _ (fun _ _ => ig _),integral_const_mul,integral_ray hz]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one_div]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  unfold g
  rw [integral_const_mul,
    integral_sub (ray_int hz _) (ray_int hz _),integral_ray hz,integral_ray hz,box_eq hn,
    Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

lemma limit_integral (hw : PrimeAnalytic w r d) (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    let v := fun p => d * w p
    Tendsto (fun S => ∫ t : ℝ, Complex.exp (-z*t) * cut v h S t) atTop
      (𝓝 (∫ t : ℝ, Complex.exp (-z*t) * offset v h t)) := by
  intro v
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖ray z 0 t‖ * (d * (log 4 * exp h) + h))
  · filter_upwards with S
    exact (Measurable.mul (by fun_prop) (Complex.measurable_ofReal.comp (cut_meas (w:=v) (h:=h) S))).aestronglyMeasurable
  · filter_upwards with S
    filter_upwards with t
    by_cases ht : 0 ≤ t
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,ray,Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
      exact mul_le_mul_of_nonneg_left (cut_bound hw hh S t) (norm_nonneg _)
    · simp [cut_neg (lt_of_not_ge ht), ray,ht]
  · exact (ray_int hz _).norm.mul_const _
  · filter_upwards with t
    exact tendsto_const_nhds.congr' ((cut_stable (w:=v) (h:=h) t).mono fun _ he => by simp only [he])

/-- For G(z) = d D(1+z) − 1/z and R the box transform, the transform of the
centered window is G(z) R(z) + (R(z) − R(0))/z. Both terms extend to Re z = 0. -/
lemma box_data (hw : PrimeAnalytic w r d) (hd : 0 < d) (hh : 0 < h) :
    ∃ L, Data (offset (fun p => d*w p) h) (d * (log 4 * exp h) + h) L := by
  obtain ⟨F,hF,hsum⟩ := hw.hasResidues
  let G (z : ℂ) := (d:ℂ) * (F (z+1) - r 1 / (z+1-1))
  have hG : ContinuousOn G {z | 0 ≤ z.re} := by
    intro z hz
    change 0 ≤ z.re at hz
    have hz' : 1 ≤ (z+1).re := by simpa
    have hc := (hF (z+1) ((by norm_num : (1:ℝ)/2 < 1).trans_le hz')).continuousAt
    have hu : ContinuousAt (fun s => F s - r 1 / (s-1)) (z+1) := by
      by_cases e : z+1 = 1
      · rw [e] at hc ⊢;exact hc
      have rz : r (z+1) = 0 := by
        rcases hz'.eq_or_lt with h|h
        · exact (hw.boundary _ h.symm).trans (ite_eq_right e)
        exact (hsum _ h).1
      simp only [rz, zero_div, sub_zero] at hc
      exact hc.sub (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr e))
    have hc₁ : ContinuousAt (fun s : ℂ => s+1) z := by fun_prop
    exact ((hu.comp (f := fun s : ℂ => s+1) hc₁).const_mul (d:ℂ)).continuousWithinAt
  have db : Differentiable ℂ (box h) := diff_slope (f := pulse h) (by unfold pulse;fun_prop)
  refine ⟨(fun z => G z * box h z + dslope (box h) 0 z), ?_, ?_, ?_, ?_, ?_⟩
  · exact measurable_of_tendsto_metrizable' atTop (fun S => cut_meas (w:=fun p => d*w p) (h:=h) S)
      (tendsto_pi_nhds.mpr fun t => tendsto_const_nhds.congr' ((cut_stable t).mono fun _ he => he.symm))
  · exact fun t => cut_bound hw hh _ t
  · exact fun t ht => cut_neg ht _
  · exact (hG.mul db.continuous.continuousOn).add (diff_slope db).continuous.continuousOn
  intro z hz
  have hl := limit_integral hw hh hz
  simp_rw [cut_integral hh _ hz] at hl
  refine tendsto_nhds_unique ?_ hl
  have sn : z ≠ 0 := by rintro rfl; simp at hz
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have heq : G z * box h z + dslope (box h) 0 z =
      (d:ℂ) * F (z+1) * box h z - h / z := by
    rw [dslope_of_ne _ sn,slope_def_field,box_zero]
    dsimp [G]
    rw [add_sub_cancel_right,hw.boundary 1 rfl,ite_eq_left rfl,sub_zero]
    field_simp
    ring
  rw [heq]
  suffices hs : HasSum (fun p : Nat.Primes => (↑((d:ℝ)*w p):ℂ) * Complex.exp (-z*log p.val))
        ((d:ℂ)*F (z+1)) from (Tendsto.mul_const _ hs).sub_const _
  apply ((hsum (z+1) (by simpa)).2.mul_left (d:ℂ)).congr_fun
  intro p
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,show 1-(z+1) = -z by ring]

def segment (s a : ℝ) : Finset Nat.Primes :=
  primes ⌊a / s⌋₊

lemma mem_segment {p : Nat.Primes} (hs : 0 < s) :
    p ∈ segment s a ↔ s * (p.val : ℝ) ≤ a := by
  rw [segment, mem_primes, Nat.le_floor_iff' p.prop.ne_zero, le_div_iff₀' hs]

/-- Fit a shortened interval around the nearby point supplied by the
Fourier test. This step uses positivity but no rate of convergence. -/
lemma interval (hw : PrimeAnalytic w r d) (hd : 0 < d)
    (ha : 0 < a) (hab : a < b) (ht : t < 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), t * (log b - log a) ≤
      ∑ p ∈ segment s b \ segment s a, d * w p := by
  let L := log b - log a
  have hL : 0 < L := sub_pos.mpr (log_lt_log ha hab)
  obtain ⟨h,hl,hu⟩ := exists_between (show max 0 (t*L) < L from
    max_lt hL (mul_lt_of_lt_one_left hL ht))
  obtain ⟨hh,ht'⟩ := max_lt_iff.mp hl
  let δ := (L-h)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hu)
  obtain ⟨F,data⟩ := box_data hw hd hh
  have ev := data.visits hδ (sub_pos.mpr ht') (-1) (by norm_num)
  have hb := ha.trans hab
  have hlim : Tendsto (fun s : ℝ => log (b/s) - δ) (𝓝[>] 0) atTop :=
    by simpa only [sub_eq_add_neg, div_eq_mul_inv, Function.comp_def] using
      tendsto_atTop_add_const_right (𝓝[>] (0:ℝ)) (-δ)
        (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hb))
  filter_upwards [self_mem_nhdsWithin,hlim.eventually ev,hlim.eventually (eventually_ge_atTop δ)]
    with s hs hy hx
  change 0 < s at hs
  obtain ⟨y,hy,hy'⟩ := hy
  have hy0 : 0 ≤ y := by linarith [(abs_lt.mp hy).1]
  simp only [offset,cut,ite_eq_left hy0] at hy'
  have sub : seen (primes ⌊exp y⌋₊) h y ⊆ segment s b \ segment s a := by
    intro p hp
    obtain ⟨hp',hp''⟩ := (Finset.mem_filter.mp hp).2
    have hpos : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
    apply Finset.mem_sdiff.mpr
    rw [mem_segment hs,mem_segment hs,not_le,← log_le_log_iff (mul_pos hs hpos) hb,
      ← log_lt_log_iff ha (mul_pos hs hpos),log_mul hs.ne' hpos.ne']
    rw [log_div hb.ne' hs.ne'] at hy
    dsimp [δ,L] at hy
    constructor <;> linarith only [hp',hp'',(abs_lt.mp hy).1,(abs_lt.mp hy).2]
  exact le_trans (by linarith only [hy'] : t*L ≤ ∑ p ∈ seen (primes ⌊exp y⌋₊) h y, d * w p)
    (Finset.sum_le_sum_of_subset_of_nonneg sub fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (hw.nonneg _))

lemma band (hd : 0 < d) (hw : PrimeAnalytic w r d) (B : Band)
    {c : ℝ} (hc : c < B.logLength / d) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s w := by
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨t, ht, hct⟩ : ∃ t : ℝ, t < 1 ∧ d * c < t * B.logLength := by
    have hlim : Tendsto (fun t ↦ t * B.logLength) (𝓝[<] 1) (𝓝 B.logLength) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto id (𝓝 (1 : ℝ)) _ from tendsto_id) (s := Set.Iio 1)).mul_const B.logLength
    exact (eventually_mem_nhdsWithin.and
      (hlim.eventually (lt_mem_nhds ((lt_div_iff₀' dp).mp hc)))).exists
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset B.intervals).mpr
    fun i hi ↦ interval hw hd (B.pos i hi) (B.lt i hi) ht] with s hs h
  let U (i : ℝ × ℝ) := segment s i.2 \ segment s i.1
  have mem {i} {p} (hp : p ∈ U i) :
      s * p.val ∈ Set.Ioc i.1 i.2 :=
    ⟨lt_of_not_ge (fun h ↦ (Finset.mem_sdiff.mp hp).2 ((mem_segment hs).mpr h)),
      (mem_segment hs).mp (Finset.mem_sdiff.mp hp).1⟩
  have disj : (B.intervals : Set _).PairwiseDisjoint U := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun p hpi hpj ↦ ?_
    rcases B.separated i hi j hj hij with h | h
    · exact (mem hpj).1.not_ge ((mem hpi).2.trans h)
    · exact (mem hpi).1.not_ge ((mem hpj).2.trans h)
  apply (mul_le_mul_iff_right₀ dp).mp
  calc
    d * c ≤ t * B.logLength := hct.le
    _ ≤ ∑ p ∈ B.intervals.biUnion U, d * w p := by
      rw [Band.logLength, Finset.mul_sum, Finset.sum_biUnion disj]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact h i hi
    _ ≤ d * B.weight s w := by
      rw [Band.weight, Finset.mul_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw.nonneg p))
      obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
      exact B.mem_primes.mpr (B.interval_subset hi (Set.Ioc_subset_Icc_self (mem hp)))

end ChebAux

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
