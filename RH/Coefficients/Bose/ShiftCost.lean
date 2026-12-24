module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Gates
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Bose.Slices

import RH.Coefficients.Bose.Basic

/-!
# Pressure bound under row shifts: the cost calculation

Given compatibility at the coefficient level (the finite `ShiftTable` hypothesis), the
shift does not increase pressure if each shift signal is available at the
corresponding row.

To produce the shifted coefficients, `Bose.fire_shift` uses
`Bose.fire_le_branch` to request extra `Y`-degrees and matching shift powers. This is score-neutral
and local. Multipliers are products of binomials (free).
-/

public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded Slices

attribute [local implicit_reducible] shift addTaps

variable {R K L X Y : Type} [CommRing R] [Field K]

section
open MvPolynomial

/-- Requested coefficient for extra degrees j, including the binomial multiplier. -/
def extra (a : Y → MvPolynomial X K) (F : MvPolynomial (X ⊕ Y) K)
    (d : X →₀ ℕ) (k j : Y →₀ ℕ) : K :=
  coeff (d.sumElim (k + j))
    (F * rename Sum.inl (j.prod fun y n => a y ^ n)) * ((k + j).choose k : K)

/-- The comparison uses only a finite list per coefficient. -/
def ShiftTable (a : Y → MvPolynomial X K) (F G : MvPolynomial (X ⊕ Y) K) : Prop :=
  ∀ d k, (Function.support (fun j => extra a F d k j)).Finite ∧
    coeff (d.sumElim k) G = ∑ᶠ j, extra a F d k j

end

variable (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)

private lemma shift_powers (e : T.I →₀ ℕ) :
    (T.shift z).powers e = Signal.shift z (T.powers e) := by
  simp only [powers, map_finsuppProd, map_pow]
  rfl

private lemma shift_score (t : ℝ) (j : Y →₀ ℕ) :
    T.score t (splitRows.symm (0, j)) =
      -(j.sum fun y k => (k : ℝ) * (T.row (.inr y)).b) / t := by
  simp only [score, splitRows_symm, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Prod.fst_zero, Prod.snd_zero, Finsupp.sum_sumElim, Finsupp.sum_zero_index, zero_add, zero_sub]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
