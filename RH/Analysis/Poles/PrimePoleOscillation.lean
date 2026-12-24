-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Analysis.Poles.PrimePoleGrowth
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The real part of the two pole terms. The argument is fixed before
the arithmetic test selects a translation. -/
open scoped ComplexConjugate
noncomputable section
namespace Disk.PrimePoles
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

def poleTerm (α c u : ℝ) (a : ℂ) (k : ℕ) := -residue α c u a / a / a^k

def unitTerm (α c u : ℝ) (a : ℂ) (k : ℕ) := -weight α c u a / a / a^k

lemma poleTerm_re (α c u : ℝ) (a : ℂ) (k : ℕ) :
    (poleTerm α c u a k).re = (Ordinary.count (arg α a):ℝ) * (unitTerm α c u a k).re := by
  have e : poleTerm α c u a k = ((Ordinary.count (arg α a):ℝ):ℂ) * unitTerm α c u a k := by
    simp only [poleTerm,unitTerm,residue,order,Complex.ofReal_natCast]
    ring
  rw [e,Complex.re_ofReal_mul]

lemma unitTerm_conj (α c u : ℝ) {a : ℂ} (h : a ≠ 1) (k : ℕ) :
    (unitTerm α c u (conj a) k).re = (unitTerm α c u a k).re := by
  have e : unitTerm α c u (conj a) k = conj (unitTerm α c u a k) := by
    simp only [unitTerm,weight_conj α c u h,map_neg,map_div₀,map_pow]
  rw [e,Complex.conj_re]

lemma phase_real (x w : ℂ) :
    (x * Complex.exp w).re = ‖x‖ * Real.exp w.re * Real.cos (w.im + x.arg) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I x,mul_assoc,← Complex.exp_add]
  rw [Complex.re_ofReal_mul,Complex.exp_re]
  simp [add_comm, mul_assoc]

lemma phase_formula (α c u : ℝ) (a : ℂ) (ha : a ≠ 0) (k : ℕ) :
    (unitTerm α c u a k).re =
      ‖weight α c 0 a‖ / ‖a‖ * Real.exp (α*(a.re-1)*u) / ‖a‖^k *
      Real.cos (α*a.im*u + (-weight α c 0 a / a).arg - k*a.arg) := by
  have e : unitTerm α c u a k = (-weight α c 0 a / a) *
      Complex.exp ((α:ℂ)*(a-1)*u - (k:ℂ)*Complex.log a) := by
    rw [Complex.exp_sub,Complex.exp_nat_mul,Complex.exp_log ha,unitTerm,weight_shift α c u,expo]
    ring
  rw [e,phase_real]
  simp only [norm_div,norm_neg,Complex.sub_re,Complex.sub_im,Complex.log_re,
    Complex.log_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.natCast_re,Complex.natCast_im,Complex.one_re,Complex.one_im,zero_mul,
    mul_zero,zero_add,add_zero,sub_zero,Real.exp_sub,Real.exp_nat_mul,
    Real.exp_log (norm_pos_iff.mpr ha)]
  rw [show α*a.im*u - k*a.arg + (-weight α c 0 a / a).arg =
      α*a.im*u + (-weight α c 0 a / a).arg - k*a.arg by ring]
  ring

theorem Pair.oscillation {α R : ℝ} {a : ℂ} (h : Pair α a R) {c : ℝ} (hc : 0 < c) :
    ∃ L : ℝ, ∃ θ : ℝ, 0 < L ∧ ∀ (u : ℝ) (k : ℕ),
      (poleTerm α c u a k).re + (poleTerm α c u (conj a) k).re =
        L * Real.exp (α*(a.re-1)*u) / ‖a‖^k * Real.cos (α*a.im*u + θ - k*a.arg) := by
  refine ⟨((Ordinary.count (arg α a):ℝ) + Ordinary.count (arg α (conj a))) * (‖weight α c 0 a‖ / ‖a‖),
    (-weight α c 0 a / a).arg,?_,?_⟩
  · have hp : 0 < Ordinary.count (arg α a) := Nat.pos_of_ne_zero h.nonzero
    have he : 0 < ‖weight α c 0 a‖ := norm_pos_iff.mpr (weight_ne h.positive hc h.right)
    have ha : 0 < ‖a‖ := zero_lt_one.trans h.outer
    positivity
  intro u k
  rw [poleTerm_re,poleTerm_re,unitTerm_conj α c u (ne_one h.outer), phase_formula α c u a (norm_pos_iff.mp (zero_lt_one.trans h.outer))]
  ring

end Disk.PrimePoles
