-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Analysis.Poles.PrimeZetaPoles
import Mathlib.Analysis.Complex.RemovableSingularity

/-! The entire multiplier for a translated interval. Each pole is split off
using a divided difference, including the removable value at the centre. -/
noncomputable section
namespace Disk.PrimePoles
open scoped ComplexConjugate Topology
open Filter Set

def expo (α u : ℝ) (z : ℂ) := Complex.exp ((α:ℂ) * (z-1) * u)

def weight (α c u : ℝ) (z : ℂ) :=
  expo α u z * (dslope (expo α c) 1 z / (α:ℂ))

lemma entire_slope {f : ℂ → ℂ} (h : Differentiable ℂ f) (p : ℂ) :
    Differentiable ℂ (dslope f p) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope
    (Filter.univ_mem : (Set.univ : Set ℂ) ∈ 𝓝 p)).mpr h.differentiableOn)

lemma expo_diff (α u : ℝ) : Differentiable ℂ (expo α u) := by
  unfold expo; fun_prop

lemma weight_diff (α c u : ℝ) : Differentiable ℂ (weight α c u) :=
  (expo_diff α u).mul ((entire_slope (expo_diff α c) 1).div_const _)

lemma weight_one {α : ℝ} (h : 0 < α) (c u : ℝ) :
    weight α c u 1 = c := by
  have hd := ((((hasDerivAt_id' (1:ℂ)).sub_const 1).const_mul (α:ℂ)).mul_const (c:ℂ)).cexp
  rw [weight,dslope_same]
  have hh : deriv (expo α c) 1 = (α:ℂ) * c := by
    unfold expo
    simpa using hd.deriv
  rw [hh]
  simp [expo, h.ne']

lemma weight_eq (α c u : ℝ) {z : ℂ} (hz : z ≠ 1) :
    weight α c u z = expo α u z * ((1-expo α c z)/(1-z)/(α:ℂ)) := by
  rw [weight,dslope_of_ne _ hz,slope_def_field,show expo α c 1 = 1 by simp [expo],
    ← neg_sub 1 z, ← neg_sub 1 (expo α c z),neg_div_neg_eq]

lemma weight_conj (α c u : ℝ) {z : ℂ} (hz : z ≠ 1) :
    weight α c u (conj z) = conj (weight α c u z) := by
  have hc : conj z ≠ 1 := by
    intro e
    apply hz
    simpa using congrArg (conj : ℂ → ℂ) e
  rw [weight_eq _ _ _ hz,weight_eq _ _ _ hc]
  simp only [expo, map_mul,map_sub,map_one,map_div₀,← Complex.exp_conj,Complex.conj_ofReal]

lemma expo_norm (α u : ℝ) (z : ℂ) :
    ‖expo α u z‖ = Real.exp (α*(z.re-1)*u) := by
  simp [expo, Complex.norm_exp,Complex.mul_re]

lemma weight_ne {α c : ℝ} {z : ℂ} (h : 0 < α) (hc : 0 < c)
    (hz : 1 < z.re) : weight α c 0 z ≠ 0 := by
  have hn : z ≠ 1 := by rintro rfl; simp at hz
  have hh : expo α c z ≠ 1 := by
    have w : 1 < ‖expo α c z‖ := by
      rw [expo_norm,Real.one_lt_exp_iff]
      exact mul_pos (mul_pos h (sub_pos.mpr hz)) hc
    exact ne_one w
  rw [weight_eq _ _ _ hn]
  exact mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (div_ne_zero
    (sub_ne_zero.mpr hh.symm) (sub_ne_zero.mpr hn.symm)) (Complex.ofReal_ne_zero.mpr h.ne'))

def rest (D : PrimeExtension) (α c u : ℝ) (S : Finset ℂ) (z : ℂ) :=
   (weight α c u z * (α:ℂ)) * analyticPart D α S z +
     (∑ b ∈ S, order α b * dslope (weight α c u) b z) -
     dslope (weight α c u) 1 z

variable {α c u R : ℝ} {a : ℂ} {S : Finset ℂ}

lemma Pair.analytic_rest (h : Pair α a R) (H : FirstCircle α a R S)
    (D : PrimeExtension) (c u : ℝ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    AnalyticAt ℂ (rest D α c u S) z := by
  have hd p := (entire_slope (weight_diff α c u) p).analyticAt z
  apply AnalyticAt.sub _ (hd 1)
  apply AnalyticAt.add ((((weight_diff α c u).analyticAt z).mul analyticAt_const).mul
    (h.analytic H D hz))
  exact Finset.analyticAt_fun_sum S
    (f:=fun b w => order α b * dslope (weight α c u) b w)
    (fun b _ => analyticAt_const.mul (hd b))

def residue (α c u : ℝ) (a : ℂ) := order α a * weight α c u a

lemma Pair.identity (h : Pair α a R) (H : FirstCircle α a R S)
    (D : PrimeExtension) (c u : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    expo α u z * ((1-expo α c z)/(1-z)) *
       D.value (arg α z) - (c:ℂ)/(1-z) -
       ∑ b ∈ S, residue α c u b / (z-b) = rest D α c u S z := by
  have h1 : z ≠ 1 := by rintro rfl; simp at hz
  have hα := Complex.ofReal_ne_zero.mpr h.positive.ne'
  have hm : expo α u z * ((1-expo α c z)/(1-z)) = weight α c u z * (α:ℂ) := by
    rw [weight_eq _ _ _ h1, mul_assoc,div_mul_cancel₀ _ hα]
  have single (b : ℂ) (hb : b ∈ S) :
      weight α c u z * (α:ℂ) * (order α b / (α:ℂ) / (z-b)) -
           order α b * dslope (weight α c u) b z = residue α c u b / (z-b) := by
    have he : z ≠ b := by
      intro e
      have := (hz.trans h.outer).ne
      exact this ((congrArg norm e).trans (H.norm b hb))
    rw [residue,dslope_of_ne _ he,slope_def_field]
    field_simp
    ring
  have total := Finset.sum_congr rfl single
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at total
  rw [←total, rest, analyticPart, hm]
  have center : weight α c u z * (α:ℂ) * adjusted D (arg α z) -
      dslope (weight α c u) 1 z =
      weight α c u z * (α:ℂ) * D.value (arg α z) - (c:ℂ)/(1-z) := by
    rw [dslope_of_ne _ h1,slope_def_field,weight_one h.positive,adjusted,
      show arg α z - 1 = -((α:ℂ)*(z-1)) by unfold arg;ring]
    field_simp
    ring
  rw [← center]
  ring

end Disk.PrimePoles
