-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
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

/-- All poles of the translated series inside R lie on the first
circle. The rightmost ones form the distinguished conjugate pair. -/
structure FirstCircle (α : ℝ) (a : ℂ) (R : ℝ) (S : Finset ℂ) : Prop where
  first : a ∈ S
  second : conj a ∈ S
  norm : ∀ z ∈ S, ‖z‖ = ‖a‖
  right : ∀ z ∈ S, z ≠ a → z ≠ conj a → z.re < a.re
  cover : ∀ z : ℂ, ‖z‖ ≤ R → riemannZeta (arg α z) = 0 → z ∈ S

/-- The leading conjugate pair. We allow ties in the distance to zero. -/

structure Pair (α : ℝ) (a : ℂ) (R : ℝ) : Prop where
  positive : 0 < α
  outer : 1 < ‖a‖
  gap : ‖a‖ < R
  inside : R < 1 + 1 / (2 * α)
  upper : 0 < a.im
  right : 1 < a.re
  zero : riemannZeta (arg α a) = 0
  circle : ∃ S, FirstCircle α a R S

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

def analyticPart (D : PrimeExtension) (α : ℝ) (S : Finset ℂ) (z : ℂ) :=
  adjusted D (arg α z) - ∑ b ∈ S, order α b / (α : ℂ) / (z-b)

private lemma at_root (D : PrimeExtension) (α : ℝ) (a : ℂ) (ha : 1/2 < (arg α a).re) :
    AnalyticAt ℂ (fun z => adjusted D (arg α z) - order α a / (α:ℂ) / (z-a)) a := by
  have h : AnalyticAt ℂ (arg α) a := by unfold arg; fun_prop
  apply ((local_adjusted D ha).comp h).congr
  filter_upwards with z
  simp only [Function.comp_apply,order,
    show arg α z - arg α a = -(α:ℂ) * (z-a) by unfold arg; ring,
    div_mul_eq_div_div, div_neg]
  ring

lemma Pair.analytic (h : Pair α a R) {S : Finset ℂ} (H : FirstCircle α a R S)
    (D : PrimeExtension) {z : ℂ} (hz : ‖z‖ ≤ R) :
    AnalyticAt ℂ (analyticPart D α S) z := by
  classical
  have hs := h.right_half hz
  let f (b w : ℂ) := order α b / (α:ℂ) / (w-b)
  have other (s : Finset ℂ) (n : z ∉ s) :
      AnalyticAt ℂ (fun w => ∑ b ∈ s, f b w) z := by
    apply Finset.analyticAt_fun_sum s (f:=f)
    intro b hb
    exact analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr (show z ≠ b from fun e => n (e.symm ▸ hb)))
  by_cases e : z ∈ S
  · apply ((at_root D α z hs).sub (other (S.erase z) (Finset.notMem_erase _ _))).congr
    filter_upwards with w
    change adjusted D (arg α w) - f z w - ∑ b ∈ S.erase z, f b w =
      adjusted D (arg α w) - ∑ b ∈ S, f b w
    rw [sub_sub,Finset.add_sum_erase S (fun b => f b w) e]
  have hn : Ordinary.count (arg α z) = 0 := by
    by_cases j : arg α z = 1
    · rw [j,Ordinary.count_zero,riemannZeta₁_one]; exact one_ne_zero
    exact (Ordinary.count_away j).mpr (fun y => e (H.cover z hz y))
  have hd : AnalyticAt ℂ (adjusted D) (arg α z) := by
    simpa [hn] using local_adjusted D hs
  exact (hd.comp (show AnalyticAt ℂ (arg α) z by unfold arg; fun_prop)).sub (other S e)

end Disk.PrimePoles
