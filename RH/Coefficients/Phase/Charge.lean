module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Phase.Local
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Local pricing charges
-/

public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [hp : Fact p.Prime]

omit [Fact p.Prime] in
theorem unitCost_pos (D : LocalData R K p) {t : ℝ} (ht : 0 < t) :
    0 < D.unitCost t := div_pos D.pos (Real.sqrt_pos.mpr ht)

omit [Fact p.Prime] in
theorem edge_pos (D : LocalData R K p) {t : ℝ} (ht : 0 < t) :
    0 < D.edge t := div_pos (lt_min zero_lt_one (D.unitCost_pos ht)) (by norm_num)

omit [Fact p.Prime] in
theorem edge_small (D : LocalData R K p) (t : ℝ) :
    D.edge t + D.edge t ≤ D.unitCost t / 2 ∧ D.edge t + D.edge t < 1 := by
  unfold edge
  constructor
  · linarith only [min_le_right (1:ℝ) (D.unitCost t)]
  · linarith only [min_le_left (1:ℝ) (D.unitCost t)]

/-- A positive exponent computable before the local price is chosen. -/
@[expose] noncomputable def fraction (D : LocalData R K p) (t : ℝ) : ℝ :=
  D.edge t / (1 + (D.c + p * D.beta))

theorem fits (D : LocalData R K p) {t : ℝ} (ht : 0 < t) :
    0 < D.fraction t ∧ D.fraction t ≤ 1 ∧
      D.fraction t * (D.c + p * D.beta) ≤ D.edge t := by
  have hc : 0 < D.c + p * D.beta := add_pos_of_pos_of_nonneg D.pos
    (mul_nonneg (Nat.cast_nonneg p) D.beta_pos.le)
  have hd := D.edge_pos ht
  have hp : 0 < D.fraction t := div_pos hd (by positivity)
  refine ⟨hp,(div_le_one (by positivity : 0 < 1 + (D.c + p * D.beta))).mpr ?_,?_⟩
  · linarith only [(D.edge_small t).2,hd,hc]
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hp.le).trans_eq
      (div_mul_cancel₀ _ (show (1:ℝ) + (D.c + p * D.beta) ≠ 0 by positivity))

omit [Fact p.Prime] in
/-- Splitting the angular budget equally between both directions of the
exchange requires log(1+j) ≤ j/(2s)+s for every s>0. -/
private lemma split_log (j : ℕ) {s : ℝ} (hs : 0 < s) :
    Real.log (j+1:ℝ) ≤ (j:ℝ)/(2*s) + s := by
  let y : ℝ := j/(2*s) + s
  have hy : 0 ≤ y := by unfold y; positivity
  have hsquare : 2*(j:ℝ) ≤ y^2 := by
    unfold y
    have cross : (j:ℝ)/(2*s)*s = (j:ℝ)/2 := by field_simp
    nlinarith only [sq_nonneg ((j:ℝ)/(2*s)-s), cross]
  apply (Real.log_le_iff_le_exp (by positivity : 0 < (j:ℝ)+1)).mpr
  calc
    (j:ℝ)+1 ≤ (y/4+1)^4 := by
      linear_combination (1/2)*hsquare + (1/16)*mul_nonneg hy (sq_nonneg (y-1)) +
        (15/16)*hy + (1/256)*sq_nonneg (y^2)
    _ ≤ (Real.exp (y/4))^4 := by
      exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 4
    _ = Real.exp y := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
