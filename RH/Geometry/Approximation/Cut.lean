module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Approximation.Offers

/-! # Upper bound from two parallel hinges

No half-plane measure or discontinuous test function has to be introduced.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real BoseMeasure
open scoped RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Compare a profile at a positive threshold with a second threshold or
with zero. Both estimates use the same logarithmic difference. -/
private lemma cost_drop {t a z x : ℝ} (ht : 0 < t) (ha : 0 < a) (hz : 0 < 1-z)
    (hx : exp (-(a/t)) - z ≤ x * exp (-(a/t))) :
    potential t a + log (1-z) ≤ x / (exp (a/t) - 1) := by
  have h := div_pos ha ht
  have h₁ := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos h))
  have h₂ := sub_pos.mpr (one_lt_exp_iff.mpr h)
  have fac : (exp (a/t)-1)*exp (-(a/t)) = 1-exp (-(a/t)) := by
    rw [sub_mul,← exp_add,add_neg_cancel,exp_zero,one_mul]
  rw [potential, neg_add_eq_sub, ← log_div hz.ne' h₁.ne']
  refine (log_le_sub_one_of_pos (div_pos hz h₁)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ h₁,add_mul,one_mul,← fac,← mul_assoc,
    div_mul_cancel₀ _ h₂.ne',fac]
  linarith only [hx]

/-- Four coordinate hinges pay for a linear tail. The estimate holds at
every positive temperature, with no constraint on the number of pieces. -/
lemma Paid.radial {t R D : ℝ} {f : PL} (ht : 0 < t) (hR : 0 < R) (hD : 0 ≤ D)
    (ball : ∀ X, ‖X‖ ≤ R → f X ≤ 0) (line : ∀ X, f X ≤ D * ‖X‖) :
    Paid t f (32 * t * D / R) := by
  let a := R / 4
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 ≤ 2 * D := by positivity
  refine Paid.diff .zero ((pays_buffer t ha).smul hd) ?_ ?_
  · rw [add_zero]
    intro X
    rcases le_or_gt ‖X‖ R with h | h
    · exact (ball X h).trans (((buffer_sum ha).smul hd).nonneg X)
    rw [PL.smul_apply,mul_comm (2:ℝ),mul_assoc]
    exact (line X).trans (mul_le_mul_of_nonneg_left
      (buffer_bound (by unfold a; linarith)) hD)

  have cost : potential t a ≤ t/a := by
    have h := cost_drop (x:=1) (z:=0) ht ha (by norm_num) (by simp)
    simp only [sub_zero,log_one,add_zero] at h
    have := div_pos ha ht
    refine h.trans ((one_div_le_one_div_of_le this
      (by linarith only [add_one_le_exp (a/t)] : a/t ≤ exp (a/t)-1)).trans_eq ?_)
    field_simp
  rw [sub_zero]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cost
    (by norm_num : 0 ≤ (4:ℝ))) hd).trans_eq ?_
  unfold a
  ring


namespace BoseInsertion.Setup

def ramp (u : Plane) (a : ℝ) : PL := (Pair.mk u (-a)).pl⁺

@[simp] lemma ramp_eval (u P : Plane) (a : ℝ) : ramp u a P = max (⟪u,P⟫ - a) 0 := by
  simp [ramp,posPart_def,sub_eq_add_neg]

lemma pays_ramp {t : ℝ} {u : Plane} (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) :
    Pays t (ramp u a) (potential t a) := by
  have heq : wireQuote t (Pair.mk u (-a)) = potential t a := by
    simp [wireQuote,hu,potential,neg_div,log_inv,one_div]
  rw [← heq]
  exact .hinge (neg_neg_of_pos ha)

/-- Choose the inner threshold so that the price drop per unit distance
is at most 1/d. The same two ramps cover every point. -/
theorem quote_cut {t : ℝ} (ht : 0 < t) {f : PL} {u : Plane} (hu : ‖u‖ = 1)
    {d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p)
    (left : ∀ P, ⟪u, P⟫ ≤ d → f P ≤ 0) (cap : ∀ P, f P ≤ p) :
    Paid t f (p/d) := by
  let a := t * log (1+d/t)
  have hx := div_pos hd ht
  have h₁ : 1 < 1+d/t := by linarith
  have ha : 0 < a := mul_pos ht (log_pos h₁)
  have hda : a < d := by
    apply (lt_div_iff₀' ht).mp
    linarith only [log_lt_sub_one_of_pos (by positivity) h₁.ne']
  have cost : potential t a - potential t d ≤ (d-a)/d := by
    have hz := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
    change potential t a - -log (1-exp (-(d/t))) ≤ _
    rw [sub_neg_eq_add]
    refine (cost_drop (x:=(d-a)/t) ht ha hz ?_).trans_eq ?_
    · have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-((d-a)/t)))
        (exp_pos (-(a/t))).le
      rw [← exp_add, show -((d-a)/t) + -(a/t) = -(d/t) by ring] at h
      linarith only [h]
    · rw [show a/t = log (1+d/t) from mul_div_cancel_left₀ _ ht.ne',
        exp_log (by positivity),add_sub_cancel_left]
      field_simp
  let c := p / (d-a)
  have hc : 0 ≤ c := div_nonneg hp (sub_nonneg.mpr hda.le)
  have hcmp : f ≤ c • ramp u a - c • ramp u d := by
    intro P
    rw [PL.sub_apply,PL.smul_apply,PL.smul_apply,ramp_eval,ramp_eval,← mul_sub]
    rcases le_or_gt ⟪u,P⟫ d with lo|hi
    · rw [max_eq_right (sub_nonpos.mpr lo),sub_zero]
      exact (left P lo).trans (mul_nonneg hc (le_max_right ..))
    rw [max_eq_left (sub_nonneg.mpr (hda.trans hi).le),max_eq_left (sub_nonneg.mpr hi.le),
      sub_sub_sub_cancel_left,show c * (d-a) = p from div_mul_cancel₀ p (sub_pos.mpr hda).ne']
    exact cap P
  refine Paid.diff ((pays_ramp hu hd).smul hc) ((pays_ramp hu ha).smul hc)
    (le_sub_iff_add_le.mp hcmp) ?_
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left cost hc).trans (le_of_eq ?_)
  unfold c
  rw [← mul_div_assoc,div_mul_cancel₀ _ (sub_pos.mpr hda).ne']

end BoseInsertion.Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis
