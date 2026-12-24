module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Rules.Defs
public import RH.Tensor.Scalars.Defs
public import RH.Coefficients.Bose.Press
public import RH.Tensor.Identities.FusionBox
import RH.Coefficients.Bose.Coeff

/-! A finite archimedean budget for a family of polynomials, computed
before any sectors or finite places are chosen. Affine reweighting as in the
pinned OpenAI Arch/Bose.lean. -/
public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

open Graded NumberField OAI.NumberTheory.Transcendence Arith

variable {K A L X : Type} [Field K] [Field A]

/-- Absolute value on integral coefficients. -/
@[expose] def normIntegral (v : InfinitePlace K) : MulRingNorm (𝓞 K) :=
  MulRingNorm.mulRingNormEquivAbsoluteValue.symm
    (v.val.comp RingOfIntegers.coe_injective)

variable (T : Bose (𝓞 K) L X) (a : X → ℝ) (b : T.I → ℝ)

/-- Dampen intercepts proportionally to budgets. -/
@[expose] def damp (c : ℝ) : Bose (𝓞 K) L X :=
  T.place (fun x => ⟨(T.row x).site, (T.row x).b - c * a x⟩)
    (fun i => ⟨(T.loc i).site, (T.loc i).b - c * b i⟩)

@[expose] def budget : Deg X T.I →+ ℝ :=
  (T.place (fun x => ⟨0, a x⟩) (fun i => ⟨0, b i⟩)).score 1

private theorem score_apply (d : Deg X T.I) (t : ℝ) :
    T.score t d =
      (d.2.sum (fun i n => n * (T.loc i).b) - d.1.sum (fun x n => n * (T.row x).b)) / t := rfl

private theorem score_damp (d : Deg X T.I) (c t : ℝ) :
    T.score t d - (damp T a b c).score t d = (c * budget T a b d) / t := by
  unfold budget
  erw [score_apply, score_apply, score_apply, div_one, ← sub_div]
  simp only [damp, Bose.place]
  congr 1
  simp_rw [mul_sub, mul_left_comm _ c, Finsupp.sum_sub, ← Finsupp.mul_sum]
  abel

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open MvPolynomial Real NumberField Graded OAI.NumberTheory.Transcendence Arith

/-- The ordinary assignment bound and one logarithm per power index.
The max also permits an empty label type. -/
@[expose] def labelCost (L : Type) := log (max 1 (Nat.card L : ℝ))

theorem table_ratios {K L X : Type} [Field K] [Finite L] [Finite X]
    (T : Bose (𝓞 K) L X) (a : X → ℝ) (b r : T.I → ℝ)
    (small : ∀ i, r i < 1) (v : InfinitePlace K)
    (ht : ∀ i l (k : ℕ), l1 (normIntegral v) (radius ∘ a) (T.tap i l ^ k) *
      exp (-b i) ^ k ≤ r i ^ k)
    (s : Finset (L × Deg X T.I)) :
    ∑ p ∈ s, v ((T.graded 1).coeff p.1 p.2) * exp (-budget T a b p.2) ≤
      exp (labelCost L + ∑ᶠ i, -log (1-r i)) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite T.I
  let := Fintype.ofFinite L
  rw [finsum_eq_sum_of_fintype]
  refine le_trans (group_le _ (fun _ : L => exp (∑ i, -log (1-r i)))
    (fun _ => mul_nonneg (v.val.nonneg _) (exp_nonneg _)) ?_ s) ?_
  · intro l u
    have H := box_ratios (normIntegral v) a b r (fun i => T.tap i l)
      small (fun i => ht i l) u
    have formula (d : Deg X T.I) :
        budget T a b d = (∑ i, d.2 i * b i) - ∑ x, d.1 x * a x := by
      unfold budget
      erw [score_apply, div_one]
      simp only [Bose.place]
      rw [Finsupp.sum_fintype, Finsupp.sum_fintype] <;> simp
    simp_rw [formula, Bose.graded_coeff,
      Bose.powers, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_apply, Pi.pow_apply]
    exact H
  · rw [Finset.sum_const,nsmul_eq_mul,exp_add,labelCost,exp_log
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    refine le_trans ?_ (le_max_right _ _)
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (s.image Prod.fst).card_le_univ

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
