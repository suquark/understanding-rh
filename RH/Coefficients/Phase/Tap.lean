module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Phase.Phase
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
import RH.Coefficients.Phase.Charge
import RH.Coefficients.Sectors.Law
import RH.Coefficients.Bose.API
import RH.Coefficients.Bose.Coeff
import RH.Coefficients.Bose.Split
import RH.Prices.Views.Pure

/-!
# Validity for actual taps

A matching tap in the system allows insertion and removal of a phase,
by tapping the signal and using the score of the tap to pay for
the coefficients of the exponential.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Graded

variable {R K L X : Type} [Field K]

namespace Bose

attribute [local implicit_reducible] addTap addTaps

open MvPowerSeries in
private lemma power_trim (z : MvPowerSeries X K) (hz : PowerSeries.HasSubst z)
    {d : X →₀ ℕ} {n : ℕ} (hn : d.degree < n) : coeff d (z ^ n) = 0 := by
  have h0 : constantCoeff z = 0 := isNilpotent_iff_eq_zero.mp hz
  exact coeff_eq_zero_of_constantCoeff_nilpotent (m := 1)
    (by simpa using h0) (Nat.one_add_le_iff.mpr hn)

open MvPowerSeries in
/-- A target of total degree m needs only the m+1 coefficients of f
with exponents 0,...,m. The same bound covers any prior weight g. -/
private lemma weighted_cut (z g : MvPowerSeries X K) (hz : PowerSeries.HasSubst z)
    (f : PowerSeries K) (d : X →₀ ℕ) :
    coeff d (g * PowerSeries.subst z f) =
      ∑ n ∈ Finset.range (d.degree + 1), coeff d (g * z ^ n) * PowerSeries.coeff n f ∧
    ∀ n ∉ Finset.range (d.degree + 1), coeff d (g * z ^ n) = 0 := by
  classical
  have small (e : (X →₀ ℕ) × (X →₀ ℕ)) (he : e ∈ Finset.antidiagonal d)
      (j : ℕ) (hj : j ∉ Finset.range (d.degree+1)) : coeff e.2 (z^j) = 0 := by
    have h : e.2 ≤ d := (Finset.mem_antidiagonal.mp he) ▸ le_add_self
    apply power_trim z hz
    exact (Finsupp.degree_mono h).trans_lt (Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hj)))
  constructor
  · rw [coeff_mul]
    simp_rw [coeff_mul,Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.range (d.degree+1))]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [PowerSeries.coeff_subst hz, finsum_eq_sum_of_support_subset _
      (s := Finset.range (d.degree+1)) ?_, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul]
      ring
    · intro j hj
      by_contra hj'
      exact hj (by simp [small e he j hj'])
  · intro n hn
    rw [coeff_mul]
    exact Finset.sum_eq_zero fun e he => by rw [small e he n hn, mul_zero]

private lemma tap_window
    (T : Bose K L X) (a : Pair) (z : Signal K L X) (f : PowerSeries K)
    (t : ℝ) (w w' : BoseWeight K L X)
    (l : L) (hz : PowerSeries.HasSubst (z l : MvPowerSeries X K))
    (hw : w' l = w l * PowerSeries.subst ↑(z l) f)
    (e : Deg X T.I) :
    (T.graded t w').coeff l e =
      ∑ j ∈ Finset.range (e.1.degree+1),
        ((T.addTap a z).graded t w).coeff l (splitTap.symm (e, j)) * PowerSeries.coeff j f ∧
    ∀ j ∉ Finset.range (e.1.degree+1),
      ((T.addTap a z).graded t w).coeff l (splitTap.symm (e, j)) = 0 := by
  rw [graded_coeff, hw, mul_right_comm]
  simp only [graded_coeff, splitTap_symm, powers_addTap, Pi.mul_apply, Pi.pow_apply,
    MvPolynomial.coe_mul, MvPolynomial.coe_pow, ← mul_assoc]
  exact weighted_cut _ _ hz f e.1

end Bose

end OAI.NumberTheory.ExtendedRiemannHypothesis
