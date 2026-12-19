module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Sectors.Word
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Word partition sums

Group sectors by copy length plus total degree. A finite binomial expansion
both bounds every sector and finds a counterexample to any smaller rate.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word

open Real Filter
open scoped Topology

variable {n : ℕ}

theorem card (n d : ℕ) :
    Nat.card (Word n d) = (n + d - 1).choose d := by
  let s := (Finset.univ : Finset (Fin n))
  let e : Word n d ≃ (s.finsuppAntidiag d) :=
    { toFun w := ⟨Finsupp.equivFunOnFinite.symm w.val, by
        simp [Finset.mem_finsuppAntidiag, s]⟩
      invFun f := ⟨f.val, (Finset.mem_finsuppAntidiag.mp f.property).1⟩
      left_inv _ := ext fun i => by simp
      right_inv _ := Subtype.ext (Finsupp.ext fun i => by simp) }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp [s]

theorem card_pos (hn : 0 < n) (d : ℕ) : 0 < Nat.card (Word n d) := by
  rw [card]
  exact Nat.choose_pos (by omega)

/-- Diagonal index M means n + d = M + 1. For d in [0,M] this fixes
a positive copy count n and sets the word count to M.choose d. -/
noncomputable def diagonal (q B : ℝ) (M d : ℕ) : ℝ :=
  Nat.card (Word (M + 1 - d) d) * q ^ d / B ^ (M + 1 - d)

theorem diagonal_sum (q B : ℝ) (M : ℕ) :
    ∑ d ∈ Finset.range (M + 1), diagonal q B M d =
      B⁻¹ * (q + B⁻¹) ^ M := by
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := Finset.mem_range.mp hd
  unfold diagonal
  rw [card, show M + 1 - d + d - 1 = M by omega,
      show M + 1 - d = M - d + 1 by omega, div_eq_mul_inv, ← inv_pow, pow_succ]
  ring

theorem card_weight_le (hn : 0 < n) {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) (d : ℕ) :
    Nat.card (Word n d) * q ^ d ≤ (1 / (1 - q)) ^ n := by
  have hp : 0 < 1 - q := sub_pos.mpr hq
  have hb : 0 < 1 / (1 - q) := by positivity
  let M := n + d - 1
  let B := 1 / (1 - q)
  have he : M + 1 - d = n := by unfold M; omega
  have h : diagonal q B M d ≤ ∑ j ∈ Finset.range (M + 1), diagonal q B M j :=
    Finset.single_le_sum (f := diagonal q B M)
      (fun j _ => by unfold diagonal B; positivity) (Finset.mem_range.mpr (by omega))
  rw [diagonal_sum, diagonal, he, show B⁻¹ = 1 - q by simp [B],
      show q + (1 - q) = 1 by ring, one_pow, mul_one] at h
  exact (div_le_one (by positivity : 0 < (1 / (1 - q)) ^ n)).mp (h.trans (sub_le_self _ hq₀))

/-- A finite list refutes any proposed B below the true base. -/
theorem finite_sector {q B : ℝ} (hB : 0 < B) (hx : 1 < q + B⁻¹)
    {k : ℕ} (hk : 3 * B / (q + B⁻¹ - 1) ^ 2 < k) :
    ∃ d ∈ Finset.range (2 * k + 1), 1 < diagonal q B (2 * k) d := by
  let x := q + B⁻¹ - 1
  have hxp : 0 < x := sub_pos.mpr hx
  have hk' : 3 * B < (k : ℝ) * x ^ 2 :=
    (div_lt_iff₀ (by positivity : 0 < x ^ 2)).mp hk
  have hk₀ : 0 < (k : ℝ) := (by positivity : 0 < 3 * B / x ^ 2).trans hk
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from by exact_mod_cast hk₀)
  have hpow : (k : ℝ) * x ≤ (q + B⁻¹) ^ k := by
    have h := one_add_mul_le_pow (show -2 ≤ x by linarith) k
    rw [show 1 + x = q + B⁻¹ by unfold x; ring] at h
    exact le_trans (le_add_of_nonneg_left one_pos.le) h
  have hlt : (2 * k + 1 : ℕ) < B⁻¹ * (q + B⁻¹) ^ (2 * k) := by
    rw [inv_mul_eq_div, lt_div_iff₀ hB, Nat.mul_comm 2 k, pow_mul]
    push_cast
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hpow 2)
    nlinarith [mul_lt_mul_of_pos_left hk' hk₀, mul_le_mul_of_nonneg_right hk₁ hB.le]
  by_contra! bad
  have h := Finset.sum_le_sum bad
  simp only [diagonal_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  exact hlt.not_ge h

theorem diagonal_lower {q B : ℝ} (_hq₀ : 0 < q) (hq : q < 1) (hB : 0 < B)
    (h : ∀ n, 0 < n → ∀ d : ℕ, Nat.card (Word n d) * q ^ d ≤ B ^ n) :
    1 / (1 - q) ≤ B := by
  by_contra! hlt
  have hx : 1 < q + B⁻¹ := by
    have hp := (lt_div_iff₀ (sub_pos.mpr hq)).mp hlt
    rw [← sub_lt_iff_lt_add', ← one_div]
    exact (lt_div_iff₀' hB).mpr hp
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * B / (q + B⁻¹ - 1) ^ 2)
  obtain ⟨d, hd, hbad⟩ := finite_sector hB hx hk
  rw [Finset.mem_range] at hd
  exact hbad.not_ge ((div_le_one (by positivity)).mpr (h _ (by omega) d))

/-- The least upper bound of word rates with dimension cost `r ≥ 0` and score per degree
`b < 0`. -/
theorem wire_le_iff {r b z : ℝ} (hr : 0 ≤ r) (hb : b < 0) :
    r * log (1 / (1 - exp (b / r))) ≤ z ↔
    ∀ n, 0 < n → ∀ d : ℕ, (r * log (Nat.card (Word n d)) + b * d) / n ≤ z := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [zero_mul, zero_add]
    constructor
    · exact fun h _ _ _ => le_trans (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hb.le (by positivity)) (by positivity)) h
    · intro h
      simpa using h 1 Nat.zero_lt_one 0
  have hq := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hb hr)
  have hpos : 0 < 1 / (1 - exp (b / r)) := one_div_pos.mpr (sub_pos.mpr hq)
  rw [← le_div_iff₀' hr, log_le_iff_le_exp hpos]
  have key (n) (hn : 0 < n) (d : ℕ) :
      (r * log (Nat.card (Word n d)) + b * d) / n ≤ z ↔
      Nat.card (Word n d) * exp (b / r) ^ d ≤ exp (z / r) ^ n := by
    have := card_pos hn d
    rw [← exp_nat_mul _ n, ← log_le_iff_le_exp (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_exp]
    field_simp
  constructor
  · exact fun h n hn d => (key n hn d).mpr <| le_trans
      (card_weight_le hn (exp_pos _).le hq d) (pow_le_pow_left₀ hpos.le h n)
  · exact fun h => diagonal_lower (exp_pos _) hq (exp_pos _)
      (fun n hn d => (key n hn d).mp (h n hn d))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
