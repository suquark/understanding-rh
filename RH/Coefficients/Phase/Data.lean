module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Local comparison parameters

The two phases have ordinary coefficients from exp(X) and exp(X/p).
The degree enters their real cost estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Parameters held fixed in a local comparison.

`R` is the coefficient ring of the Bose system; `K` the priced field. Images of
`φ` will be assumed integral for all prices considered.
The constant `c` relates the thermal parameter `c/t` to profile scale `t`.

We leave charges/prices themselves out of the datum, to obtain estimates uniform
over all admissible prices. -/
structure LocalData (R K : Type) (p : ℕ) [CommRing R] [Field K] where
  c : ℝ
  pos : 0 < c
  φ : R →+* K

namespace LocalData

variable {R K : Type} [CommRing R] [Field K] {p : ℕ} (D : LocalData R K p)

/-- Unit of lowering `β_p` (in rescaled coordinates). -/
def beta : ℝ := D.c * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * Real.log p

theorem beta_pos [Fact p.Prime] : 0 < D.beta := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact mul_pos (mul_pos D.pos (div_pos (sub_pos.mpr hp) (pow_pos (lt_trans zero_lt_one hp) _)))
    (Real.log_pos hp)

/-- Unmarked exponential coefficient `c_j`. -/
def coeff (_D : LocalData R K p) (j : ℕ) : K := 1 / (j.factorial : K)

section
variable [CharZero K]

/-- Set q=true for the Frobenius correction exp(X/p), false for exp(X). -/
def basis (_D : LocalData R K p) (q : Bool) : PowerSeries K :=
  if q then PowerSeries.rescale ((p:K)⁻¹) (PowerSeries.exp K) else PowerSeries.exp K

theorem coeff_exp (j : ℕ) : PowerSeries.coeff j (D.basis false) = D.coeff j := by
  simp [basis, coeff, PowerSeries.coeff_exp]

theorem coeff_ne_zero (j : ℕ) : D.coeff j ≠ 0 :=
  div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)

end

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
