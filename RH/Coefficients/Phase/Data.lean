module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The hot absolute value and the common embedding determine the coefficient
discount for every row of the correction table. -/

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

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
