module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Exchange.Defs
public import RH.Coefficients.Exchange.Sides
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
import RH.Coefficients.Bose.Basic
import RH.Coefficients.Sectors.Law
import RH.Coefficients.Masks.Defs
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Phase.Charge

/-!
# The pressure cost of an exchange

* **Return exchange**: an inverse diagonal bound uses a positive
  rescaling and one explicit displacement of each intercept.
* **Thermal exchange**: We may lower all intercepts of the simple
  mask by the charge nβ **and** perform the exchange. Any drop in
  pressure is o(1).

Here β is the displayed saving for each tag. Intercept shifts
account separately for reciprocal factorials and for the saving.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Graded Pressure.Exchange

namespace Pair

/-- When turning a row into a tap or vice versa, negate intercept. -/
def dual (a : Pair) : Pair := ⟨a.site, -a.b⟩

variable (a : Pair)

@[simp] lemma dual_site : a.dual.site = a.site := rfl
@[simp] lemma dual_b : a.dual.b = -a.b := rfl

@[simp] lemma dual_dual : a.dual.dual = a := Pair.ext rfl (neg_neg _)

lemma dual_neg (x) : a.dual (-x) = -a x := by
  simp [apply_def, add_comm]

end Pair

namespace LocalData

variable {R K L X I Y : Type} [CommRing R] [Field K] {p : ℕ}

/-- Dual of lowered pair, for use with thermal prices. -/
def loweredDual (D : LocalData R K p) (n : ℕ) (a : Pair) : Pair :=
  (a + Pair.mk 0 (-(n * D.beta))).dual

lemma loweredDual_site (D : LocalData R K p) (n : ℕ) (a : Pair) :
    (D.loweredDual n a).site = a.site := by simp [loweredDual]

@[simp] lemma loweredDual_zero (D : LocalData R K p) (a : Pair) :
    D.loweredDual 0 a = a.dual := by
  simp [loweredDual, show Pair.mk 0 0 = 0 from rfl]

lemma loweredDual_neg (D : LocalData R K p) (n : ℕ) (a : Pair) (x) :
    D.loweredDual n a (-x) = n * D.beta - a x := by
  simp [loweredDual, Pair.dual_neg, sub_eq_add_neg]

variable [CharZero K] [Fact p.Prime]
    {D : LocalData R K p} {t : ℝ}

variable [Fintype Y]

omit [Fact p.Prime] in
/-- Compare the actual entries with one common one-dimensional table.
This identity is independent of the old degrees and labels. -/
lemma log_diagonal (D : LocalData R K p) (v : AbsoluteValue K ℝ) (d : Deg X I)
    (k : ℕ) (j : Y →₀ ℕ) :
    Real.log (v (D.multiplier (split.symm (d, Finsupp.single () k, j)))) =
      (∑ y, Real.log (v (D.coeff (j y)))) -
        Real.log (v (D.coeff k)) := by
  have hr (i : ℕ) : v (D.rowFactor i) = v (D.coeff i) := by
    rw [rowFactor, map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul]
  rw [multiplier_block, map_mul, map_prod, map_inv₀]
  simp_rw [hr]
  have hz (i) := v.ne_zero (D.coeff_ne_zero i)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun _ _ => hz _) (inv_ne_zero (hz k)),
    Real.log_inv, Real.log_prod (fun _ _ => hz _), sub_eq_add_neg]

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
