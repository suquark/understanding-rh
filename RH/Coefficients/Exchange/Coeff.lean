module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Sectors.Split
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# The coefficient identity for exchanging rows with taps

This is the formal-series identity underlying the exchange in the
chapter "Frobenius and the pressure of a product". Here the would-be
marker has been specialized to a scalar and can be absorbed into the
formal exponential parameter in all exponential terms. See `pair_entry` and `exchange_from_pair`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange

open MvPowerSeries
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

variable {I σ K : Type*}

section
variable [CommRing K] [Fintype I]

private lemma coeff_sum_X_pow (r : I →₀ ℕ) (n : ℕ) :
    coeff r ((∑ i : I, X i : MvPowerSeries I K) ^ n) =
      if r.degree = n then (r.multinomial : K) else 0 := by
  have h := MvPolynomial.coeff_sum_X_pow_of_fintype (R := K) r n
  rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_pow,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum] at h
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
    apply_ite Nat.cast, Nat.cast_zero] at h
  exact h

private lemma coeff_share_pow (r : I →₀ ℕ) (d : ℕ) (z : K) :
    coeff r ((C z - ∑ i : I, X i) ^ d) =
      if r.degree ≤ d then
        (-1) ^ r.degree * r.multinomial * z ^ (d - r.degree) * d.choose r.degree
      else 0 := by
  rw [sub_eq_neg_add, add_pow, map_sum]
  have h (i : ℕ) :
      coeff r ((-(∑ i : I, (X i : MvPowerSeries I K))) ^ i *
        C z ^ (d - i) * (d.choose i : MvPowerSeries I K)) =
      if i = r.degree then
        (-1) ^ i * r.multinomial * z ^ (d - i) * d.choose i else 0 := by
    rw [neg_pow, show (-1 : MvPowerSeries I K) = C (-1) by simp, ← map_pow C, ← map_pow C,
      ← map_natCast C,
      coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_sum_X_pow]
    by_cases hi : i = r.degree <;> simp [hi, Eq.comm]
  simp_rw [h]
  simp

end

section
variable [Finite σ] [CommRing K]

/-- Substituting `x·U` and extracting in the extra variable `U`. -/
lemma coeff_subst_mul_fresh (f : PowerSeries K) (x : MvPowerSeries σ K) (n : ℕ) :
    coeff (Finsupp.single () n) (sumEquivRight
      (PowerSeries.subst (rename Sum.inl x * X (Sum.inr ())) f)) =
      C ((PowerSeries.coeff n) f) * x ^ n := by
  classical
  have ha : PowerSeries.HasSubst (rename Sum.inl x * X (Sum.inr ())) := by
    simp [PowerSeries.HasSubst]
  ext s
  rw [coeff_sumEquivRight, PowerSeries.coeff_subst ha, finsum_eq_single _ n]
  · rw [← coeff_sumEquivRight, map_pow, map_mul, sumEquivRight_X_inr, sumEquivRight_rename_inl,
      mul_pow, ← map_pow C, coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one, coeff_C_mul,
      smul_eq_mul]
  · intro j hj
    rw [← coeff_sumEquivRight, map_pow, map_mul, sumEquivRight_X_inr, sumEquivRight_rename_inl,
      mul_pow, ← map_pow C, coeff_C_mul, coeff_X_pow]
    simp [hj.symm]

private lemma coeff_mul_fresh_pow (f : MvPowerSeries Unit K) (m n : ℕ) :
    coeff (Finsupp.single () n) (f * X () ^ m) =
      if m ≤ n then coeff (Finsupp.single () (n - m)) f else 0 := by
  rw [X_pow_eq, coeff_mul_monomial]
  simp

end

variable [Fintype I] [Field K] [CharZero K]

private lemma exchange_scalar (q : K) (r : I →₀ ℕ) (d : ℕ) (hr : r.degree ≤ d) :
    q ^ d / d.factorial * ((-1) ^ r.degree * r.multinomial * d.choose r.degree) =
      (∏ i, (-q) ^ r i / (r i).factorial) *
        (q ^ (d - r.degree) / (d - r.degree).factorial) := by
  have hrfl : (d.choose r.degree : K) * (r.degree.factorial : K) *
      ((d - r.degree).factorial : K) = (d.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
  have ht : (∏ i, ((r i).factorial : K)) * (r.multinomial : K) =
      (r.degree.factorial : K) := by
    rw [Finsupp.degree_eq_sum, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    exact_mod_cast Nat.multinomial_spec Finset.univ (⇑r)
  have hq : q ^ d = q ^ r.degree * q ^ (d - r.degree) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have h (n : ℕ) : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hg : (∏ i, ((r i).factorial : K)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => h _
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, neg_pow, hq]
  field_simp [h]
  rw [← hrfl, ← ht]
  ring

open scoped Classical in
/-- A finite recurrence on old degrees. For a given (n,s), every
coefficient requested in the recurrence has degree ≤ s. -/
def residual {σ K : Type*} [Semiring K]
    (x g : (σ →₀ ℕ) → K) : ℕ → (σ →₀ ℕ) → K
  | 0, s => g s
  | n+1, s => ∑ z ∈ Finset.antidiagonal s, residual x g n z.1 * x z.2

omit [CharZero K] in
theorem residual_eq (x g : MvPowerSeries σ K) (n : ℕ) (s : σ →₀ ℕ) :
    residual (fun d => coeff d x) (fun d => coeff d g) n s = coeff s (g * x^n) := by
  classical
  induction n generalizing s with
  | zero => simp [residual]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, coeff_mul, residual]
    exact Finset.sum_congr rfl fun z _ => by rw [ih]

omit [CharZero K] in
/-- Truncating both inputs above the target box does not change the answer. -/
lemma residual_box {x g x' g' : (σ →₀ ℕ) → K} (n : ℕ) (s : σ →₀ ℕ)
    (hx : ∀ e ≤ s, x e = x' e) (hg : ∀ e ≤ s, g e = g' e) :
    residual x g n s = residual x' g' n s := by
  classical
  induction n generalizing s with
  | zero => exact hg _ le_rfl
  | succ n ih =>
    rw [residual, residual]
    refine Finset.sum_congr rfl fun z hz => ?_
    have he := Finset.mem_antidiagonal.mp hz
    have hl : z.1 ≤ s := he ▸ le_self_add
    have hr : z.2 ≤ s := he ▸ le_add_self
    rw [ih z.1 (fun e h => hx e (h.trans hl)) (fun e h => hg e (h.trans hl)), hx z.2 hr]
open scoped Classical in
/-- Return the old coefficient if all its exponents fit under s. -/
def trim (s : σ →₀ ℕ) (x : MvPowerSeries σ K) (d : σ →₀ ℕ) : K :=
  if d ≤ s then coeff d x else 0

omit [CharZero K] in
theorem residual_trim (x g : MvPowerSeries σ K) (n : ℕ) (s : σ →₀ ℕ) :
    residual (trim s x) (trim s g) n s = coeff s (g * x^n) := by
  rw [← residual_eq]
  exact residual_box n s (fun e he => by simp [trim,he]) (fun e he => by simp [trim,he])

/-- Both entries use exactly one residual coefficient. The same formula
also applies to a zero scalar parameter and to an empty index set. -/
theorem pair_entry [Finite σ]
    (x g : MvPowerSeries σ K) (q : K) (r : I →₀ ℕ) (d : ℕ) (s : σ →₀ ℕ) :
    (coeff (sumIndex (s, r))
        (rename Sum.inl g * (rename Sum.inl x - ∑ i, X (Sum.inr i)) ^ d),
      coeff (sumIndex (s, Finsupp.single () d))
        (rename Sum.inl g *
          (PowerSeries.subst (rename Sum.inl x * X (Sum.inr ()))
            (PowerSeries.rescale q (PowerSeries.exp K)) *
          ∏ i, X (Sum.inr ()) ^ r i))) =
      if r.degree ≤ d then
        let z := residual (trim s x) (trim s g) (d-r.degree) s
        (((-1 : K) ^ r.degree * r.multinomial * d.choose r.degree) * z,
          (q ^ (d-r.degree) / (d-r.degree).factorial) * z)
      else (0,0) := by
  rw [← coeff_sumEquivRight, ← coeff_sumEquivRight]
  simp only [map_mul, map_sub, map_sum, map_prod, map_pow, sumEquivRight_rename_inl,
    sumEquivRight_X_inr]
  rw [coeff_C_mul, coeff_share_pow, coeff_C_mul, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_eq_sum, coeff_mul_fresh_pow, coeff_subst_mul_fresh,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  split
  · rw [map_div₀, map_one, map_natCast, ← mul_div_assoc, mul_one, residual_trim]
    have h1 :
        g * ((-1 : MvPowerSeries σ K) ^ r.degree * (r.multinomial : MvPowerSeries σ K) * x ^ (d-r.degree) * (d.choose r.degree : MvPowerSeries σ K)) =
        C (((-1 : K) ^ r.degree * r.multinomial * d.choose r.degree)) * (g * x^(d-r.degree)) := by
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one]
      ring
    rw [h1, coeff_C_mul, mul_left_comm g (C _), coeff_C_mul]
  · simp

/-- Single-copy coefficient identity behind the exchange. On the left,
`I` row variables and a power-`d` tap of the remaining share. On the right,
a fresh single row variable, an exponential phase, and powers of the row.
`g` stands for any surrounding weight/tap monomial independent of the
fresh variables. Note each outside multiplier uses just one leg (on
the right, a product over individual legs), and neither uses `s`,
the pre-existing row degrees. -/
theorem exchange_from_pair [Finite σ]
    (x g : MvPowerSeries σ K) (q : K) (r : I →₀ ℕ) (d : ℕ) (s : σ →₀ ℕ) :
    (q ^ d / d.factorial) *
      coeff (sumIndex (s, r))
        (rename Sum.inl g * (rename Sum.inl x - ∑ i, X (Sum.inr i)) ^ d) =
    (∏ i, (-q) ^ r i / (r i).factorial) *
      coeff (sumIndex (s, Finsupp.single () d))
        (rename Sum.inl g *
          (PowerSeries.subst (rename Sum.inl x * X (Sum.inr ()))
            (PowerSeries.rescale q (PowerSeries.exp K)) *
          ∏ i, X (Sum.inr ()) ^ r i)) := by
  have h := pair_entry x g q r d s
  split at h
  · next hr =>
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      rw [h₁, h₂, ← mul_assoc, exchange_scalar q r d hr, mul_assoc]
  · obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    rw [h₁, h₂, mul_zero, mul_zero]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
