import Tests.Support.Payments
import RH.Prices.Places.Joint.PayerRows

/-! Verify the formulas independently of the generated tests. -/
namespace ExactPrice.CertificateL1
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting
open Certified Certified.RationalRead ExactPrice.Issue ExactPrice.RationalOnly

example (c : RawCode) : l1Mass c = ∑ i, (c.coeff i).num.natAbs := rfl

example {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) (j : Job) :
    (j.task w).mass = l1Mass j.cell := rfl

example (j : Job) (p : ↥j.primes) (c : RawCode) :
    Issue.tag (Issue.atPrime j p c) =
      some (j.primes,j.cell,l1Mass j.cell,j.rate,p.val) := rfl

example {X A I : Type} [Fintype I] (r : ℚ) (H : A → X) (P : I → A → X)
    (a : A) (m : ℕ) (x : X → ℝ) (δ : ℝ) :
    (budget r H P Finset.univ.toList a m).holds δ x ↔
      -δ ≤ (∑ i, (x (P i a) - x (H a)/(r:ℝ))) + Real.log m :=
  budget_ok r H P a m x δ

example (b : Panel) (x : Issue.Reading → ℝ) (h : Payments.Balanced b x) :
    0 ≤ (∑ p, (Payments.P b.target x p b.target.cell - Payments.H b.target x b.target.cell)) +
      Real.log ((∑ i, (b.target.cell.coeff i).num.natAbs : ℕ) : ℝ) :=
  h.target

/-- In the units of equation rheight, the global entry stays unchanged.
Multiply the stored local reading and the log of the mass by the same
positive task rate. -/
theorem paper_height (b : Panel) (x : Issue.Reading → ℝ) (h : Payments.Balanced b x) :
    (∑ p, (x (Issue.global b.target.cell) -
      (b.target.rate : ℝ) * x (Issue.atPrime b.target p b.target.cell))) ≤
      (b.target.rate : ℝ) * Real.log (l1Mass b.target.cell) := by
  have hr : 0 < (b.target.rate : ℝ) := by exact_mod_cast b.target.rate_pos
  have pay : -(∑ p, (Payments.P b.target x p b.target.cell -
      Payments.H b.target x b.target.cell)) ≤ Real.log (l1Mass b.target.cell) :=
    neg_le_iff_add_nonneg'.mpr h.target
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left pay hr.le)
  rw [← Finset.sum_neg_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [neg_sub,mul_sub,Payments.H,mul_div_cancel₀ _ hr.ne']
  rfl

#print axioms paper_height
#print axioms project_job
#print axioms job_full
#print axioms ExactPrice.budget_ok
#print axioms Algebraic.local_ok
#print axioms local_supply
#print axioms Issue.tag_ok
#print axioms Issue.charges
#print axioms Issue.Panel.sound
#print axioms RationalOnly.equal_iff
#print axioms RationalOnly.scanned
#print axioms RationalOnly.preserve
#print axioms Certificate.verified
#print axioms Certificate.confirmed
#print axioms Certificate.printed
#print axioms Payments.paid_at
#print axioms Payments.balanced
#print axioms Payments.solved
#print axioms Payments.total
end ExactPrice.CertificateL1
