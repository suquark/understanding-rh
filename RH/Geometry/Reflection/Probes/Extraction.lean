module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Sectors.Law
import RH.Prices.Views.Pure
import RH.Coefficients.Bose.Split
import Mathlib.LinearAlgebra.Lagrange

/-!
# Extracting a basis leg via a tap

Bose to ordinary label-copy extraction by finite interpolation, via a sector kernel.
Used for `r:frobread`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor Finset Graded

/-- Interpolate only the symbols in S. All other output rows are identically zero. -/
private lemma image_vander {k : Type} [Field k] [DecidableEq k] (S : Finset k) :
    ∃ L : k → ℕ → k, (∀ j n, L j n ≠ 0 → n < S.card) ∧
      ∀ j x, x ∈ S → (∑ n ∈ range S.card, L j n * x ^ n) = if x = j then 1 else 0 := by
  let p (j : k) := Lagrange.basis S id j
  have hb (j : k) (hj : j ∈ S) : (p j).natDegree < S.card := by
    unfold p
    rw [Lagrange.natDegree_basis Function.injective_id.injOn hj]
    exact Nat.sub_lt (card_pos.mpr ⟨j, hj⟩) Nat.zero_lt_one
  refine ⟨fun j n => if j ∈ S then (p j).coeff n else 0, ?_, ?_⟩
  · intro j n hn
    dsimp only at hn
    split at hn
    · exact (Polynomial.le_natDegree_of_ne_zero hn).trans_lt (hb j ‹_›)
    · exact (hn rfl).elim
  intro j x hx
  by_cases hj : j ∈ S
  · simp only [ite_eq_left hj]
    rw [← Polynomial.eval_eq_sum_range' (hb j hj)]
    split
    · subst x
      exact Lagrange.eval_basis_self Function.injective_id.injOn hj
    · exact Lagrange.eval_basis_of_ne (v := id) (Ne.symm ‹_›) hx
  · have h : x ≠ j := fun e => hj (e ▸ hx)
    simp [hj, h]

variable {k K L X : Type} [Field K]

private lemma coeff_addTap_C (T : Bose K L X) (a : Pair) (z : L → K)
    (t : ℝ) (w : BoseWeight K L X)
    (l : L) (d : Deg X T.I) (n : ℕ) :
    ((T.addTap a (Signal.C z)).graded t w).coeff l (splitTap.symm (d, n)) =
      (T.graded t w).coeff l d * z l ^ n := by
  change MvPowerSeries.coeff d.1
      (w l * (↑((T.addTap a (Signal.C z)).powers
        (d.2.sumElim (Finsupp.single () n)) l) : MvPowerSeries X K)) = _
  rw [powers_addTap, Pi.mul_apply, Pi.pow_apply, Signal.C_apply, ← map_pow,
    MvPolynomial.coe_mul, MvPolynomial.coe_C, ← mul_assoc, MvPowerSeries.coeff_mul_C]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
