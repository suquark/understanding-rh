module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Gates
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Bose.Slices
public import Mathlib.RingTheory.MvPowerSeries.Order

import RH.Coefficients.Bose.Basic

/-!
# Pressure bound under row shifts: the cost calculation

Given compatibility at the coefficient level (the finite `ShiftTable` hypothesis), the
shift does not increase pressure if each shift signal is available at the
corresponding row.

To produce the shifted coefficients, we branch (`press_le_branch`),
requesting extra `Y`-degrees and matching shift powers. This is score-neutral
and local. Multipliers are products of binomials (free).
-/

public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded Slices

attribute [local implicit_reducible] shift addTaps

variable {R K L X Y : Type} [CommRing R] [Field K]

section
open MvPowerSeries
variable [Finite X]

/-- Requested coefficient for extra degrees j, including the binomial multiplier. -/
def extra (a : Y → MvPowerSeries X K) (F : MvPowerSeries (X ⊕ Y) K)
    (d : X →₀ ℕ) (k j : Y →₀ ℕ) : K :=
  coeff (d.sumElim (k + j))
    (F * rename Sum.inl (j.prod fun y n => a y ^ n)) * ((k + j).choose k : K)

/-- The comparison uses only a finite list per coefficient. -/
def ShiftTable (a : Y → MvPowerSeries X K) (F G : MvPowerSeries (X ⊕ Y) K) : Prop :=
  ∀ d k, (Function.support (fun j => extra a F d k j)).Finite ∧
    coeff (d.sumElim k) G = ∑ᶠ j, extra a F d k j

variable {a : Y → MvPowerSeries X K} {F G : MvPowerSeries (X ⊕ Y) K}

lemma table_of_cover [TopologicalSpace K] [T2Space K] (hs : HasShift a F G)
    (cover : ∀ d k, (Function.support (fun j => extra a F d k j)).Finite) :
    ShiftTable a F G := by
  intro d k
  exact ⟨cover d k, (hs.coeff_formula d k).tsum_eq.symm.trans (tsum_eq_finsum (cover d k))⟩

/-- A positive-order displacement consumes at least one old degree per copy. -/
lemma extra_degree (h : ∀ y, constantCoeff (a y) = 0) (d : X →₀ ℕ) (k j : Y →₀ ℕ)
    (hne : extra a F d k j ≠ 0) : j.degree ≤ d.degree := by
  unfold extra at hne
  rw [coeff_flat, slice_mul_rename] at hne
  have hi := order_le (left_ne_zero_of_mul hne)
  have hj : (↑j.degree : ℕ∞) ≤ (j.prod fun y n => a y ^ n).order := by
    rw [Finsupp.degree_apply, Finsupp.prod, Nat.cast_sum]
    exact (Finset.sum_le_sum (fun y _ => le_order_pow_of_constantCoeff_eq_zero _ (h y))).trans
      (le_order_prod (fun y => a y ^ j y) j.support)
  have hh : (↑j.degree : ℕ∞) ≤ d.degree :=
    (hj.trans le_add_self).trans (le_order_mul.trans hi)
  exact_mod_cast hh

lemma positive_table [Finite Y] [TopologicalSpace K] [T2Space K] (h : ∀ y, constantCoeff (a y) = 0)
    (hs : HasShift a F G) : ShiftTable a F G :=
  table_of_cover hs fun d k =>
    (Finsupp.finite_of_degree_le (σ := Y) d.degree).subset
      fun j hj => extra_degree h d k j hj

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
