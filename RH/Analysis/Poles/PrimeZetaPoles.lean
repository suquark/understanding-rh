import RH.Analysis.PrimeCounts.PrimeGenerator

/-! Under s(z) = 1 - α(z-1), the disk of radius R has real part
at least 1-α(R-1). The residue law applies throughout the closed disk
when R < 1+1/(2α). -/
noncomputable section
namespace Disk.PrimePoles
open scoped ComplexConjugate Topology
open Filter OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

def arg (α : ℝ) (z : ℂ) := 1 - (α:ℂ) * (z-1)

def order (α : ℝ) (z : ℂ) : ℂ := Ordinary.count (arg α z)

/-- The nearest poles are the only possible zeros in the large disk. -/
structure Pair (α : ℝ) (a : ℂ) (R : ℝ) : Prop where
  positive : 0 < α
  outer : 1 < ‖a‖
  gap : ‖a‖ < R
  inside : R < 1 + 1 / (2 * α)
  upper : 0 < a.im
  right : 1 < a.re
  zero : riemannZeta (arg α a) = 0
  only : ∀ z : ℂ, ‖z‖ ≤ R → riemannZeta (arg α z) = 0 → z = a ∨ z = conj a

variable {α R : ℝ} {a : ℂ}

lemma ne_one {z : ℂ} (h : 1 < ‖z‖) : z ≠ 1 := by
  intro e
  simp [e] at h

lemma arg_ne_one (h : 0 < α) {z : ℂ} (hz : z ≠ 1) : arg α z ≠ 1 := by
  simp [arg, sub_eq_zero, h.ne',hz]

lemma Pair.distinct (h : Pair α a R) : a ≠ conj a := by
  intro e
  have k := congrArg Complex.im e
  rw [Complex.conj_im] at k
  linarith [h.upper]

lemma Pair.nonzero (h : Pair α a R) : Ordinary.count (arg α a) ≠ 0 := by
  rw [Ne, Ordinary.count_away (arg_ne_one h.positive (ne_one h.outer))]
  exact not_not.mpr h.zero

lemma Pair.right_half (h : Pair α a R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    1 / 2 < (arg α z).re := by
  have hα := h.positive
  have he : (z.re - 1) * (2 * α) < 1 := by
    apply (lt_div_iff₀ (by positivity : 0 < 2 * α)).mp
    linarith [h.inside,Complex.re_le_norm z]
  simp only [arg,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  linarith

/-- Removing the real pole leaves residue minus the order of each zero. -/
def adjusted (D : PrimeExtension) (s : ℂ) := D.value s - 1/(s-1)

private lemma local_adjusted (D : PrimeExtension) {s : ℂ} (hs : 1/2 < s.re) :
    AnalyticAt ℂ (fun w => adjusted D w + (Ordinary.count s : ℂ)/(w-s)) s := by
  by_cases h : s = 1
  · subst s
    apply (D.analytic _ hs).congr
    exact Eventually.of_forall fun w => by simp [adjusted,Ordinary.residue]; ring
  apply ((D.analytic _ hs).sub (analyticAt_const (v:=(1:ℂ)) |>.div
    (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h))).congr
  exact Eventually.of_forall fun w => by simp [adjusted,Ordinary.residue,h]; ring

def analyticPart (D : PrimeExtension) (α : ℝ) (a z : ℂ) :=
  adjusted D (arg α z) - order α a / (α : ℂ) / (z-a) -
    order α (conj a) / (α : ℂ) / (z-conj a)

private lemma at_root (D : PrimeExtension) (α : ℝ) (a : ℂ) (ha : 1/2 < (arg α a).re) :
    AnalyticAt ℂ (fun z => adjusted D (arg α z) - order α a / (α:ℂ) / (z-a)) a := by
  have h : AnalyticAt ℂ (arg α) a := by unfold arg; fun_prop
  apply ((local_adjusted D ha).comp h).congr
  filter_upwards with z
  simp only [Function.comp_apply,order,
    show arg α z - arg α a = -(α:ℂ) * (z-a) by unfold arg; ring,
    div_mul_eq_div_div, div_neg]
  ring

lemma Pair.analytic (h : Pair α a R) (D : PrimeExtension) {z : ℂ} (hz : ‖z‖ ≤ R) :
    AnalyticAt ℂ (analyticPart D α a) z := by
  have hs := h.right_half hz
  by_cases e : z = a
  · subst z
    exact (at_root D α a hs).sub (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr h.distinct))
  by_cases f : z = conj a
  · subst z
    apply ((at_root D α (conj a) hs).sub (analyticAt_const (v:=order α a / (α:ℂ)) |>.div
      (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr e))).congr
    filter_upwards with w
    simp only [Pi.sub_apply, Pi.div_apply, id, analyticPart]
    ring
  have hn : Ordinary.count (arg α z) = 0 := by
    by_cases j : arg α z = 1
    · rw [j,Ordinary.count_zero,riemannZeta₁_one]; exact one_ne_zero
    apply (Ordinary.count_away j).mpr
    intro hζ
    exact (h.only z hz hζ).elim e f
  have hd : AnalyticAt ℂ (adjusted D) (arg α z) := by
    simpa [hn] using local_adjusted D hs
  have ha := hd.comp (show AnalyticAt ℂ (arg α) z by unfold arg; fun_prop)
  exact (ha.sub (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr e))).sub
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr f))

end Disk.PrimePoles
