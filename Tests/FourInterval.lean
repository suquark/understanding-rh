import RH.RampMainSingle
import RH.RampWitness
import Lean.Util.FoldConsts
open Filter Real Set MeasureTheory Lean
noncomputable section

/-! Optional comparisons at a single degree. The two geometric lemmas
use only translation invariance and trigonometry. The remaining checks
compare this procedure to the bound for an isolated pair. -/
namespace Disk.Binary

theorem common_shifts {n : ℕ} (d : Fin n → ℝ) (B : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ E : Set ℝ, volume E ≤ ENNReal.ofReal B →
      ∃ v : ℝ, ∀ j, v + d j ∈ Icc R (2*R) ∧ v + d j ∉ E := by
  have fit : ∀ᶠ R : ℝ in atTop, ∀ j, 4*|d j| ≤ R :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [fit,eventually_gt_atTop (max 0 (2*n*B))] with R short long
  intro E hE
  let bad (j : Fin n) := (fun v => v + d j) ⁻¹' E
  have small : volume (⋃ j, bad j) < volume (Icc (5*R/4) (7*R/4)) := by
    refine (measure_iUnion_fintype_le volume bad).trans_lt ?_
    simp only [bad,measure_preimage_add_right,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Real.volume_Icc]
    apply lt_of_le_of_lt (mul_le_mul_right hE (n:ENNReal))
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    obtain ⟨pos,big⟩ := max_lt_iff.mp long
    exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by linarith,by linarith⟩
  obtain ⟨v,hv,out⟩ := not_subset.mp (fun sub => small.not_ge (measure_mono sub))
  refine ⟨v,fun j => ⟨?_,fun h => out (mem_iUnion.mpr ⟨j,h⟩)⟩⟩
  constructor <;> linarith only [hv.1,hv.2,short j,le_abs_self (d j),neg_le_abs (d j)]

def phaseShift (γ : ℝ) {n : ℕ} (j : Fin n) : ℝ := (j:ℝ)*(2*π/n)/γ

/-- Choose the nearest angle modulo a turn. -/
theorem phase_pick {γ : ℝ} (hg : γ ≠ 0) {n : ℕ} (hn : 0 < n) (v φ : ℝ) :
    ∃ j : Fin n, cos (π/n) ≤ cos (γ*(v+phaseShift γ j)+φ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let x := γ*v+φ
  obtain ⟨m,lo,hi⟩ := (existsUnique_sub_zsmul_mem_Ico
    (show 0 < 2*π/(n:ℝ) by positivity) (-x) (-(π/n))).exists
  rw [zsmul_eq_mul] at lo hi
  have near : |x+m*(2*π/n)| ≤ π/n := abs_le.mpr
    ⟨by linarith only [hi,show 2*π/n = π/n + π/n by ring],by linarith⟩
  have top := Int.emod_lt_of_pos m (show (0:ℤ) < n by omega)
  let j : Fin n := ⟨(m%(n:ℤ)).toNat,by omega⟩
  have he : (j:ℝ)+(n:ℝ)*((m/(n:ℤ):ℤ):ℝ) = m := by
    have hi : 0 < (n:ℤ) := by omega
    have he := Int.emod_add_mul_ediv m n
    rw [← Int.toNat_of_nonneg (Int.emod_nonneg m hi.ne')] at he
    exact_mod_cast he
  refine ⟨j,?_⟩
  rw [← Real.cos_add_int_mul_two_pi (γ*(v+phaseShift γ j)+φ) (m/n),
    show γ*(v+phaseShift γ j)+φ+(m/(n:ℤ):ℤ)*(2*π) = x+m*(2*π/n) by
      rw [← he]; unfold x phaseShift; field_simp; ring,← cos_abs (x+m*(2*π/n))]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (div_le_self pi_pos.le (by exact_mod_cast hn)) near


theorem four_in_interval {L U B γ : ℝ} (hg : γ ≠ 0) (hB : 0 ≤ B)
    (wide : 3*(π/(2*|γ|)) + 4*B < U-L)
    (E : Set ℝ) (small : volume E ≤ ENNReal.ofReal B) :
    let h := π/(2*|γ|)
    ∃ v : ℝ, (∀ j : Fin 4, v+j*h ∈ Icc L U ∧ v+j*h ∉ E) ∧
      ∀ φ : ℝ, ∃ j : Fin 4, √2/2 ≤ cos (γ*(v+j*h)+φ) := by
  intro h
  have pos : 0 < |γ| := abs_pos.mpr hg
  have hp : 0 < h := by unfold h; positivity
  let bad (j : Fin 4) := (fun v : ℝ => v+j*h) ⁻¹' E
  have enough : volume (⋃ j, bad j) < volume (Icc L (U-3*h)) := by
    refine (measure_iUnion_fintype_le volume bad).trans_lt ?_
    simp only [bad, measure_preimage_add_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.volume_Icc]
    refine (mul_le_mul_right small (↑(4:ℕ):ENNReal)).trans_lt ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_lt_ofReal_iff'.mpr
    constructor <;> push_cast <;> unfold h <;> linarith
  obtain ⟨v,hv,out⟩ := not_subset.mp (fun sub => enough.not_ge (measure_mono sub))
  refine ⟨v,fun j => ⟨?_,fun m => out (mem_iUnion.mpr ⟨j,m⟩)⟩,?_⟩
  · have top : (j:ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
    exact ⟨hv.1.trans (le_add_of_nonneg_right (by positivity)),
      by linarith only [hv.2,mul_le_mul_of_nonneg_right top hp.le]⟩
  · intro φ
    obtain ⟨ψ,eq⟩ : ∃ ψ : ℝ, ∀ u, cos (γ*u+φ) = cos (|γ| * u+ψ) := by
      rcases hg.lt_or_gt with neg|pos
      · exact ⟨-φ,fun u => by rw [abs_of_neg neg,show -γ*u + -φ = -(γ*u+φ) by ring,cos_neg]⟩
      · exact ⟨φ,by simp [abs_of_pos pos]⟩
    obtain ⟨j,high⟩ := phase_pick pos.ne' (by decide : 0 < 4) v ψ
    norm_num [cos_pi_div_four] at high
    refine ⟨j,?_⟩
    rw [eq,show (j:ℝ)*h = phaseShift |γ| j by unfold h phaseShift; norm_num; ring]
    exact high

/-- The extra length assertion in the paper follows by adding all
successful points of this phase to the excluded set. -/
theorem phase_volume {L U B γ : ℝ} (hg : γ ≠ 0) (hB : 0 ≤ B)
    (wide : 3*(π/(2*|γ|)) + 4*B < U-L)
    (E : Set ℝ) (small : volume E < ENNReal.ofReal B) (φ : ℝ) :
    ENNReal.ofReal ((U-L-3*(π/(2*|γ|)))/4-B) <
      volume {u ∈ Icc L U | u ∉ E ∧ √2/2 ≤ cos (γ*u+φ)} := by
  let S := {u ∈ Icc L U | u ∉ E ∧ √2/2 ≤ cos (γ*u+φ)}
  let a := (U-L-3*(π/(2*|γ|)))/4-B
  have ha : 0 ≤ a := by unfold a; linarith
  have finite : volume E ≠ ⊤ := ne_top_of_lt small
  have he : (volume E).toReal < B := by
    simpa only [ENNReal.toReal_ofReal hB] using
      (ENNReal.toReal_lt_toReal finite ENNReal.ofReal_ne_top).mpr small
  by_contra! low
  have few : volume (E ∪ S) ≤ ENNReal.ofReal ((volume E).toReal + a) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ha, ENNReal.ofReal_toReal finite]
    exact (measure_union_le _ _).trans (add_le_add le_rfl low)
  obtain ⟨v,good,pick⟩ := four_in_interval hg (add_nonneg ENNReal.toReal_nonneg ha)
    (L:=L) (U:=U) (by unfold a; linarith) _ few
  obtain ⟨j,high⟩ := pick φ
  exact (good j).2 (Or.inr ⟨(good j).1,fun bad => (good j).2 (Or.inl bad),high⟩)

#print axioms four_in_interval
#print axioms phase_volume


/-- At scale t the arithmetic bound must permit every prescribed set S. -/
def PeakAt (J : ℕ) (α κ : ℝ) (t : ℕ) : Prop :=
  ∀ S : Set ℝ, S ⊆ Icc 0 (log (b t)) →
    ENNReal.ofReal (2*cap) < volume S →
      ∃ u ∈ S, primeSum α (log 2) u ⌊α*T J t⌋₊ - log 2 ≤
        2 * exp (-κ * T J t)

def FrequentPeakBound (J : ℕ) (α κ : ℝ) : Prop := ∃ᶠ t : ℕ in atTop, PeakAt J α κ t

/-- Choose one starting translation for all positions, before the phase. -/
theorem peak_group_at (J : ℕ) (α κ γ : ℝ) (n : ℕ) :
    ∀ᶠ t : ℕ in atTop, PeakAt J α κ t → ∃ v : ℝ, ∀ j : Fin n,
      let u := v + phaseShift γ j
      u ∈ Icc (√(T J t)) (2*√(T J t)) ∧
      primeSum α (log 2) u ⌊α*T J t⌋₊ - log 2 ≤ 2 * exp (-κ * T J t) := by
  have grows := tendsto_sqrt_atTop.comp (T_tendsto J)
  filter_upwards [grows.eventually (common_shifts (phaseShift γ (n:=n)) (2*cap)),
    b_tendsto.eventually_gt_atTop 1,(T_tendsto J).eventually_ge_atTop 0,
    grows.eventually_ge_atTop (2*(2*(J:ℝ)+100))] with t peaks hb ht fit
  have eq : T J t = (2*(J:ℝ)+100)*log (b t) := primeLog J hb
  have room : 2*√(T J t) ≤ log (b t) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(J:ℝ)+100)
    change 2*(2*(J:ℝ)+100) ≤ √(T J t) at fit
    linarith only [mul_le_mul_of_nonneg_right fit (sqrt_nonneg (T J t)),sq_sqrt ht,eq]
  intro sample
  let bad := {u ∈ Icc (√(T J t)) (2*√(T J t)) |
      2 * exp (-κ * T J t) < primeSum α (log 2) u ⌊α*T J t⌋₊ - log 2}
  have few : volume bad ≤ ENNReal.ofReal (2*cap) := by
    by_contra! big
    obtain ⟨u,hu,small⟩ := sample bad (fun u h => Icc_subset_Icc (sqrt_nonneg _) room h.1) big
    exact hu.2.not_ge small
  obtain ⟨v,good⟩ := peaks bad few
  exact ⟨v,fun j => ⟨(good j).1,le_of_not_gt (fun h => (good j).2 ⟨(good j).1,h⟩)⟩⟩

private lemma contour_margin (J : ℕ) (C : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℕ in atTop, ∀ u ∈ Icc (√(T J t)) (2*√(T J t)), C*u ≤ d*T J t := by
  filter_upwards [(T_tendsto J).eventually_ge_atTop 0,
    (tendsto_sqrt_atTop.comp (T_tendsto J)).eventually_ge_atTop (2*|C| /d)] with t ht h
  intro u hu
  have fit : 2*|C| ≤ √(T J t)*d := (div_le_iff₀ hd).mp h
  calc
    C*u ≤ |C| * (2*√(T J t)) :=
      mul_le_mul (le_abs_self _) hu.2 ((sqrt_nonneg _).trans hu.1) (abs_nonneg _)
    _ = (2*|C|) * √(T J t) := by ring
    _ ≤ (√(T J t)*d) * √(T J t) := mul_le_mul_of_nonneg_right fit (sqrt_nonneg _)
    _ = d*T J t := by rw [mul_comm _ d,mul_assoc,←sq,sq_sqrt ht]

/-- The binary argument uses the weight interval of length log 2,
including in the analytic residue. No arithmetic result for another
base is used. -/
theorem pole_bound_frequent {J : ℕ} {α κ R : ℝ} {a : ℂ} (bound : FrequentPeakBound J α κ)
    (h4 : 4 ≤ α) (pole : PrimePoles.Pair α a R) : κ ≤ α * log ‖a‖ := by
  refine pole_bound_samples (J:=J) h4 pole (fun C θ B d hd => ⟨1,?_⟩)
  have peaks := bound.mp (peak_group_at J α κ (α*a.im) 4)
  apply peaks.mp
  filter_upwards [contour_margin J C hd,
    (tendsto_sqrt_atTop.comp (T_tendsto J)).eventually_ge_atTop B] with t fit late pick
  obtain ⟨v,good⟩ := pick
  obtain ⟨j,aligned⟩ := phase_pick (mul_pos pole.positive pole.upper).ne' (by decide : 0 < 4)
    v (θ-⌊α*T J t⌋₊*a.arg)
  norm_num [cos_pi_div_four] at aligned
  obtain ⟨hu,small⟩ := good j
  refine ⟨_,0,(sqrt_nonneg _).trans hu.1,late.trans hu.1,fit _ hu,?_,?_⟩
  · simpa only [Fin.val_zero,Nat.add_zero,add_sub_assoc] using aligned
  · simpa only [Fin.val_zero,Nat.add_zero] using small

open private analytic_scale from RH.Analysis.PrimeCounts.BinaryMomentLength

theorem degree_length_at {J t k : ℕ} {α : ℝ}
    (hα : 36 ≤ α * (primeDelta J)^2) (ht : α ≤ t) (hk : |(k:ℝ)-α*T J t| ≤ t)
    (arith : ∀ e : Fin (C J t) → ℤ, (∀ i, -(t:ℤ) ≤ e i ∧ e i < t) →
      volume (bad J t e) < ENNReal.ofReal cap) :
    volume {u ∈ Set.Icc 0 (log (b t)) |
      (32*log (m J t)+2)/m J t < primeSum α (log 2) u k - log 2} < ENNReal.ofReal cap := by
  obtain ⟨e,he,fit⟩ := moment_vector hα ht hk
  have lb := log_nonneg (show 1 ≤ (b t:ℝ) by exact_mod_cast b_pos t)
  refine lt_of_le_of_lt (measure_mono ?_) (arith e he)
  rintro u ⟨hu,high⟩
  exact ⟨⟨(neg_nonpos.mpr lb).trans hu.1,hu.2⟩,fun p => high.not_ge (moment_pass (m_pos ..) (fit u hu) p)⟩

#print axioms degree_length_at

/-- The hypothesis is checked on all binary translations of every individual
cell. The exceptional set in the conclusion concerns the infinite prime sum. -/
theorem moments_length_at {J t : ℕ} {α : ℝ}
    (hα : 36 ≤ α * (primeDelta J)^2) (ht : α ≤ t)
    (arith : ∀ e : Fin (C J t) → ℤ, (∀ i, -(t:ℤ) ≤ e i ∧ e i < t) →
      volume (bad J t e) < ENNReal.ofReal cap) :
    volume {u ∈ Set.Icc 0 (log (b t)) |
      (32*log (m J t)+3)/m J t < primeSum α (log 2) u ⌊α*T J t⌋₊ - log 2} <
        ENNReal.ofReal (2*cap) := by
  obtain ⟨pt,_,_,hT⟩ := analytic_scale hα ht
  have ha : 0 < α := by
    by_contra! n
    linarith [mul_nonpos_of_nonpos_of_nonneg n (sq_nonneg (primeDelta J))]
  have tt : (1:ℝ) ≤ t := by exact_mod_cast pt
  have hk : |(⌊α*T J t⌋₊:ℝ)-α*T J t| ≤ t :=
    abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (α*T J t)],
      by linarith [Nat.floor_le (mul_nonneg ha.le (show 0 ≤ T J t by linarith))]⟩
  refine lt_of_le_of_lt (measure_mono ?_) ((degree_length_at hα ht hk arith).trans_le
    (ENNReal.ofReal_le_ofReal (by linarith [cap_pos])))
  exact fun u hu => ⟨hu.1,lt_of_le_of_lt
    (div_le_div_of_nonneg_right (by linarith) (by positivity)) hu.2⟩

theorem peaks_of_integer (run : IntegerCriterion) {J : ℕ} (hJ : 100000 ≤ J)
    {α κ : ℝ} (hα : 36 ≤ α * (primeDelta J)^2)
    (less : κ < (J:ℝ)/(2*J+100)) : FrequentPeakBound J α κ := by
  apply (run J hJ).frequently.mp
  filter_upwards [eventually_ge_atTop ⌈α⌉₊,exponential_majorant less] with t ht loss ok
  have low : α ≤ t := (Nat.le_ceil α).trans (by exact_mod_cast ht)
  have small := moments_length_at hα low (checkScale_sound hJ ok)
  intro S sub large
  by_contra! fail
  refine (large.trans (lt_of_le_of_lt (measure_mono ?_) small)).false
  exact fun u hu => ⟨sub hu,loss.trans_lt (fail u hu)⟩

end Disk.Binary

/- An alternative estimate with a larger starting scale and the weaker
exponent (J-1)/(2J+100). The theorem on the radius uses the exact exponent. -/
namespace Disk
open scoped ComplexConjugate

/-- A lower bound tested only at a rightmost conjugate pair on the nearest circle. -/
def NearestBound : Prop :=
  ∀ (J : ℕ), 100000 ≤ J → ∀ (α : ℝ), 4 ≤ α →
    256 ≤ α * (1 / (4 * (J:ℝ) + 200)) ^ 2 →
    ∀ (a : ℂ) (R : ℝ), 1 < ‖a‖ → ‖a‖ < R → R < 1 + 1 / (2 * α) →
    0 < a.im → 1 < a.re → riemannZeta (1 - (α : ℂ) * (a - 1)) = 0 →
    (∀ z : ℂ, ‖z‖ ≤ R → riemannZeta (1 - (α : ℂ) * (z - 1)) = 0 →
      z = a ∨ z = conj a) →
    ((J:ℝ) - 1) / (2 * (J:ℝ) + 100) ≤ α * Real.log ‖a‖

end Disk

namespace Disk
def primeKappa (J : ℕ) : ℝ := ((J:ℝ)-1) / (2*(J:ℝ)+100)

namespace Binary

def Translated : Prop :=
  ∀ J : ℕ, 100000 ≤ J → ∀ α : ℝ, 256 ≤ α * (primeDelta J)^2 →
    ∀ᶠ t : ℕ in atTop, ∀ S : Set ℝ, S ⊆ Set.Icc 0 (log (b t)) →
    ENNReal.ofReal (2*cap) < volume S →
      ∃ u ∈ S, primeSum α (log 2) u ⌊α*T J t⌋₊ - log 2 ≤
        2 * exp (-primeKappa J * T J t)

def PeakBound (J : ℕ) (α κ : ℝ) : Prop := ∀ᶠ t : ℕ in atTop, PeakAt J α κ t

theorem pole_bound {J : ℕ} {α κ R : ℝ} {a : ℂ} (bound : PeakBound J α κ)
    (h4 : 4 ≤ α) (pole : PrimePoles.Pair α a R) : κ ≤ α * log ‖a‖ :=
  pole_bound_frequent (J := J) (Filter.Eventually.frequently bound) h4 pole

open scoped ComplexConjugate in
theorem nearest (bound : Translated) : NearestBound := by
  intro J hJ α h4 budget a R hr hR inside hi ha zero pair
  refine pole_bound (J := J) (κ := primeKappa J) (a := a) (R := R)
    (bound J hJ α budget) h4 ⟨by linarith,hr,hR,inside,hi,ha,zero,?_⟩
  refine ⟨{a,conj a},by simp,by simp,?_,?_,?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> simp
  · intro z hz h₁ h₂
    simp [h₁,h₂] at hz
  · intro z hz h
    simpa using pair z hz h

end Binary
end Disk

namespace Disk.Binary

example {J : ℕ} {α κ R : ℝ} {a : ℂ} (bound : PeakBound J α κ)
    (h4 : 4 ≤ α) (pole : PrimePoles.Pair α a R) : κ ≤ α * log ‖a‖ := pole_bound bound h4 pole

example {J : ℕ} {α κ R : ℝ} {a : ℂ} (bound : FrequentPeakBound J α κ)
    (h4 : 4 ≤ α) (pole : PrimePoles.Pair α a R) : κ ≤ α * log ‖a‖ := pole_bound_frequent bound h4 pole

example (bound : Translated) : NearestBound := nearest bound

example (run : IntegerCriterion) {J : ℕ} (hJ : 100000 ≤ J)
    {α κ : ℝ} (hα : 36 ≤ α * (primeDelta J)^2)
    (less : κ < (J:ℝ)/(2*J+100)) : FrequentPeakBound J α κ := peaks_of_integer run hJ hα less

-- Inspect the actual application to a natural number. Elaboration of
-- a numeral may supply an OfNat instance around the literal.
run_cmd do
  let env ← getEnv
  let some d := env.find? ``pole_bound_frequent | throwError "no pole proof"
  let some proof := d.value? (allowOpaque := true) | throwError "missing pole proof body"
  for (name,arity,idx) in [(``peak_group_at,5,4),(``phase_pick,6,2)] do
    let some e := proof.find? (fun e => e.isAppOfArity name arity)
       | throwError "missing application of {name}"
    let k := e.getAppArgs[idx]!
    let value := if k.isAppOfArity ``OfNat.ofNat 3 then k.getAppArgs[1]! else k
    unless value == mkRawNatLit 4 do throwError "wrong number of positions in {name}: {k}"
    logInfo m!"{name} applied at exactly four positions"

end Disk.Binary

#print axioms Disk.Binary.pole_bound_frequent
#print axioms Disk.Binary.peaks_of_integer
#print axioms Disk.Binary.nearest

/- The older estimate uses a weighted sum on a shorter window. Its
exceptional length is checked independently of the degree block. -/
namespace Disk.Binary
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

def window (J t : ℕ) (W : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑' p : Nat.Primes, dLog p * (if |log p.val - T J t + u| ≤ 2 * log (b t) / 3 then
    W (log p.val - T J t + u) else 0)

theorem bad_iff (J t : ℕ) (e : Fin (C J t) → ℤ) (u : ℝ) :
    u ∈ bad J t e ↔ u ∈ Set.Icc (-log (b t)) (log (b t)) ∧
      log 2 + 32*log (m J t)/(m J t) < ∑ i, cell J t i (e i) u := by
  change (_ ∧ ¬ Pass _ _) ↔ _
  rw [pass_iff (m_pos ..),not_le,cell_sum]

namespace Mix

-- The optional Lipschitz version in Section 17.1 uses a bound per prime.
-- It is independent of the monotone tail estimate in the main theorem.
section
open Finset
variable {J t : ℕ}

/-- Any subwindow of the half-open log interval may be used downstream.
The same weights work for every u and every such subwindow. -/
private theorem compare_lipschitz (W : ℝ → ℝ) (w : Fin (C J t) → Shifts t → ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (major : ∀ i j, W (left J t i j) ≤ w i j)
    (lip : ∀ x y, W x ≤ W y + (b t:ℝ)*|x-y|)
    (R : ℝ → Prop) [DecidablePred R]
    (sub : ∀ y, R y → -log (b t) < y ∧ y ≤ log (b t))
    (hb : 2 < b t) (hlog : log (U J t) ≤ b t)
    {u : ℝ} (hu : u ∈ Set.Icc (-log (b t)) (log (b t))) :
    (∑' p : Nat.Primes, dLog p * (if R (log p.val-T J t+u) then W (log p.val-T J t+u) else 0))
      ≤ (∑ i, ∑ j, w i j * cell J t i j.val u) + 1/(2*m J t:ℝ) := by
  let y (p : Nat.Primes) := log p.val-T J t+u
  let g (i : Fin (C J t)) (j : Shifts t) (p : Nat.Primes) :=
    if left J t i j < y p ∧ y p ≤ right J t i j then dLog p else 0
  let cost := M J t * ((b t:ℝ)/C J t)
  have nn (p i j) : 0 ≤ w i j * g i j p := by
    apply mul_nonneg (hw i j)
    unfold g
    split <;> [exact mass_nonneg_prime p;exact le_rfl]
  have cost_bound : (U J t:ℝ) * cost ≤ 1/(2*m J t:ℝ) := by
    have hu : 0 < (U J t:ℝ) := by exact_mod_cast U_pos J t
    have b0 : 1 ≤ (b t:ℝ) := by exact_mod_cast b_pos t
    have bp := zero_lt_one.trans_le b0
    calc
      _ = M J t / b t := by
        unfold cost
        rw [show C J t = U J t * b t^2 by unfold C U; ring]
        push_cast
        field_simp
      _ ≤ M J t := div_le_self (by unfold M; positivity) b0
      _ ≤ 2 * M J t := le_mul_of_one_le_left (by unfold M; positivity) (by norm_num)
      _ ≤ _ := (numerical J hb hlog).2.2
  have cost0 : 0 ≤ cost := by unfold cost M; positivity
  have term (p : Nat.Primes) (hp : p ∈ primes J t) :
      dLog p * (if R (y p) then W (y p) else 0)
       ≤ (∑ i, ∑ j, w i j * g i j p) + cost := by
    split
    · rename_i hr
      have hy := sub _ hr
      obtain ⟨i,j,hl,hu'⟩ := cover J hy
      have lt : W (y p) ≤ w i j + (b t:ℝ)/C J t := by
        refine (lip _ (left J t i j)).trans (add_le_add (major i j) ?_)
        rw [abs_of_pos (sub_pos.mpr hl), ← mul_one_div]
        exact mul_le_mul_of_nonneg_left
          ((sub_le_sub_right hu' _).trans (width J t i j)) (by positivity)
      refine (mul_le_mul_of_nonneg_left lt (mass_nonneg_prime p)).trans ?_
      rw [mul_add, mul_comm (dLog p) (w i j)]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right (dLog_bound hlog hp hu.2 hy.1)
        (by positivity))
      calc
        _ = w i j * g i j p := by simp [g,hl,hu']
        _ ≤ ∑ k, w i k * g i k p := single_le_sum (fun k _ => nn p i k) (mem_univ j)
        _ ≤ _ := single_le_sum (fun k _ => sum_nonneg fun l _ => nn p k l) (mem_univ i)
    · rw [mul_zero]
      exact add_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => nn p i j) cost0
  rw [tsum_eq_sum (s:=primes J t)]
  · refine (sum_le_sum term).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    refine add_le_add ?_ ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_bound J t)) cost0).trans cost_bound)
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [sum_comm]
    exact sum_le_sum fun j _ => (mul_sum _ _ _).symm.le
  · intro p hp
    rw [ite_eq_right, mul_zero]
    exact fun h => hp (in_list hu.1 p (sub _ h).2)

/-- The same vector works for all translations and for every subwindow. -/
private theorem common_lipschitz {J t : ℕ} (ht : 0 < t)
    (hb : 2 < b t) (hlog : log (U J t) ≤ b t)
    (W : ℝ → ℝ) (hn : ∀ x, 0 ≤ W x)
    (lip : ∀ x y, W x ≤ W y + (b t:ℝ)*|x-y|)
    (prob : ∀ x ∈ Set.Icc 0 (log 2), ∑ j ∈ Finset.Ico (-(t:ℤ)) t, W (x+j*log 2) ≤ 1) :
    ∃ e : Fin (C J t) → ℤ, (∀ i, -(t:ℤ) ≤ e i ∧ e i < t) ∧
    ∀ u ∈ Set.Icc (-log (b t)) (log (b t)), ∀ R : ℝ → Prop, ∀ [DecidablePred R],
    (∀ y, R y → -log (b t) < y ∧ y ≤ log (b t)) →
    (∑' p : Nat.Primes, dLog p * (if R (log p.val - T J t + u) then
      W (log p.val - T J t + u) else 0)) ≤ (∑ i, cell J t i (e i) u) + 1/(m J t:ℝ) := by
  let : Nonempty (Shifts t) := ⟨⟨0,mem_Ico.mpr (by omega)⟩⟩
  let w (i : Fin (C J t)) (j : Shifts t) := W (left J t i j)
  let g (i : Fin (C J t)) (j : Shifts t) := cell J t i j.val
  have hw : ∀ i j, 0 ≤ w i j := fun i j => hn _
  have pos : 0 < rate J t := by unfold rate; have := m_pos J t; positivity
  obtain ⟨E,n,upper,cover⟩ := all_marks (J:=J) hb
  have hg (s : ℝ) (h : s ∈ E) (i : Fin (C J t)) (j : Shifts t) :
      g i j s ∈ Set.Icc 0 (M J t) := bounded (by omega) hlog (upper s h) i j
  obtain ⟨small,price,_⟩ := numerical J hb hlog
  obtain ⟨e,fit⟩ := round_finite E w g hw (left_sum J W prob) hg pos small
    (by exact_mod_cast n : (E.card:ℝ) ≤ (U J t:ℝ)^3)
  refine ⟨fun i => (e i).val, fun i => mem_Ico.mp (e i).property, ?_⟩
  intro u hu R dec sub
  refine (compare_lipschitz W w hw (fun _ _ => le_rfl) lip R sub hb hlog hu).trans ?_
  obtain ⟨s,h,eq⟩ := cover u hu
  have bound := fit s h
  rw [Fintype.card_fin] at bound
  have deficit := le_of_mul_le_mul_left (bound.trans price) pos
  simp_rw [eq]
  unfold g at deficit
  rw [show 1/(m J t:ℝ) = 1/(2*m J t) + 1/(2*m J t) by ring]
  linarith only [deficit]

end

/-- The arithmetic input has a separate exceptional set for every vector of
shifts. The conclusion has one exceptional set for the prescribed weight. -/
theorem weighted_length {J t : ℕ} (ht : 0 < t)
    (hb : 2 < b t) (hlog : log (U J t) ≤ b t)
    {D : Set ℝ} (md : MeasurableSet D) (hd : D ⊆ Set.Icc (-log (b t)) (log (b t)))
    {B L : ℝ}
    (arith : ∀ e : Fin (C J t) → ℤ, (∀ i, -(t:ℤ) ≤ e i ∧ e i < t) →
      volume {u ∈ D | B < ∑ i, cell J t i (e i) u} < ENNReal.ofReal L)
    (W : ℝ → ℝ) (hn : ∀ x, 0 ≤ W x)
    (lip : ∀ x y, W x ≤ W y + (b t:ℝ)*|x-y|)
    (prob : ∀ x ∈ Set.Icc 0 (log 2), ∑ j ∈ Finset.Ico (-(t:ℤ)) t, W (x+j*log 2) ≤ 1)
    (R : ℝ → Prop) [DecidablePred R]
    (sub : ∀ y, R y → -log (b t) < y ∧ y ≤ log (b t)) :
    volume {u ∈ D | B + 2/(m J t:ℝ) <
      ∑' p : Nat.Primes, dLog p * (if R (log p.val - T J t + u) then
        W (log p.val - T J t + u) else 0)} < ENNReal.ofReal (2*L) := by
  have _ := md  -- This argument is retained for the original public interface.
  obtain ⟨e,he,fit⟩ := common_lipschitz ht hb hlog W hn lip prob
  have enough := arith e he
  have hL : 0 < L := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le enough)
  refine lt_of_le_of_lt (measure_mono ?_) (enough.trans_le
    (ENNReal.ofReal_le_ofReal (show L ≤ 2*L by linarith)))
  rintro u ⟨hu,high⟩
  refine ⟨hu,?_⟩
  have hm : 0 < (m J t:ℝ) := by exact_mod_cast m_pos ..
  rw [show 2/(m J t:ℝ) = 1/(m J t:ℝ) + 1/(m J t:ℝ) by ring] at high
  linarith only [high.trans_le (fit u (hd hu) R sub),show 0 < 1/(m J t:ℝ) by positivity]

end Mix

#print axioms window
#print axioms bad_iff
#print axioms Mix.weighted_length
end Disk.Binary
