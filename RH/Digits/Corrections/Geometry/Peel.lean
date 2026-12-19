module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Digits.Recovery.Splitting.Tree
public import RH.Digits.Corrections.Geometry.Grid
public import RH.Digits.Corrections.Geometry.Geometry
import RH.Tactics.Scl

/-!
# Peel profile and fast-step inequality

For a fast block choose a nonnegative linear-part profile that vanishes
on the source sector and dominates the clock profile on the destination.
This proves the same clock-time separation and also gives a segment
profile in which the individual base-q digits can be read.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params} {c : Frame p} (g : Grid c)

/-- Peel propagation profile. -/
def Frame.h (c : Frame p) (P : Plane) : ℝ := max (10 * c.ell P) 0

variable {u : Plane → ℝ}

private lemma Frame.h_wall (c : Frame p) (P : Plane) :
    c.h P ≤ p.Z * ‖P‖ := by
  have he := le_of_abs_le (c.abs_ell_le P)
  apply max_le
  · calc
      10 * c.ell P ≤ 10 * (p.M ^ 3 * ‖P‖) := by gcongr
      _ ≤ _ := by scl -generic unfold [Params.Z] only [p.lower, norm_nonneg P]
  · scl -generic unfold [Params.Z] only [p.lower, norm_nonneg P]

/-- If `u` is the support function of the letter body, we can pay for
everything controlled by the length of a move using the free knowledge body
whose support is the max on the right. -/
private lemma Frame.pay (c : Frame p)
    (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P)
    (Q : Plane) :
    (20 / p.a * p.M ^ 4) * ‖Q‖ ≤ max (u Q) (p.V * Q 0) := by
  by_cases h : c.Ix.interior Q
  · apply le_max_of_le_right
    calc
      _ ≤ (20 / p.a * p.M ^ 4) * ((1 + p.M) * Q 0) :=
        mul_le_mul_of_nonneg_left (c.norm_bit h)
          (mul_nonneg (div_nonneg (by norm_num) (rates p).2.2.1.le) (by positivity))
      _ ≤ _ := by
        scl -generic unfold [Params.V, Params.a, Params.k] only [p.lower, h.1]
  · apply le_max_of_le_left
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (wx Q h)
    scl -generic unfold [Params.Z, Params.a, Params.k] only [p.lower]

private lemma positive {i : g.Bin} (h : i ≠ Fan.Bin.back) {P : Plane}
    (hs : P ∈ g.fan.inside i) : 0 < c.ell P := by
  cases i with
  | back => contradiction
  | _ => exact hs.1

private theorem Frame.shape (c : Frame p) : View.Knows.OnCell c.h := by
  refine ⟨Cell.seg ((10:ℝ) • c.normal), funext fun P => ?_⟩
  rw [Cell.support_seg,real_inner_smul_left]
  rfl

private theorem Frame.letter_h (c : Frame p) (hu : ∀ P, 0 ≤ u P)
    (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P) (P : Plane) : c.h P ≤ u P := by
  by_cases h : c.Ix.interior P
  · exact max_le ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) (c.ell_bit h).2).trans (hu P))
      (hu P)
  · exact (c.h_wall P).trans (wx P h)

theorem Grid.peel
    (hu : ∀ P, 0 ≤ u P) (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P) :
    PeelGeom p u g.fan.inside g.time g.ends c.h where
  nonneg _ := le_max_right _ _
  shape := c.shape
  wall := c.h_wall
  letter := c.letter_h hu wx
  read i hi P hp := by
    have hw := g.end_inside hi hp
    have h := c.ell_output hw
    apply le_max_of_le_left
    linarith only [h, mul_le_mul_of_nonneg_right
      (show 1 / 10 ≤ 1 - 2 * ρ p by linarith only [rates p]) hw.1.le]
  separator src dst fast := by
    by_cases back : src = Fan.Bin.back
    · subst src
      refine ⟨c.h, c.shape, c.h_wall, ?_, fun _ _ => le_rfl,
        fun P => (c.letter_h hu wx P).trans (le_max_left ..)⟩
      intro P hP
      exact max_le (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (show c.ell P < 0 from hP).le) le_rfl
    let t := g.time src + 5 * δ p
    let f (P : Plane) := max ((20 / p.a) * c.lag t P) 0
    have ha := (rates p).2.2.1
    have ht : |t| ≤ 2 := by
      dsimp [t]
      rw [abs_le]
      constructor <;> linarith only [g.time_bounds src, rates p]
    have pos : 0 < 20 / p.a := div_pos (by norm_num) ha
    have bound (P : Plane) : f P ≤ 20 / p.a * p.M ^ 4 * ‖P‖ := by
      rw [mul_assoc]
      exact max_le (mul_le_mul_of_nonneg_left (le_of_abs_le (c.abs_lag_le ht P)) pos.le)
        (by positivity)
    refine ⟨f, ?_, ?_, ?_, ?_, fun P => (bound P).trans (c.pay wx P)⟩
    · refine ⟨Cell.seg ((20 / p.a) • c.normalLag t), funext fun P => ?_⟩
      rw [Cell.support_seg,real_inner_smul_left,c.lag_inner]
    · intro P
      refine (bound P).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      scl -generic unfold [Params.Z, Params.a, Params.k] only [p.lower]
    · intro P hs
      have he := positive g back hs
      have late := (g.stamp he (g.fan.inside_subset_cover src hs)).2.resolve_left
        (by linarith only [fast,ha,g.time_bounds dst])
      exact max_le (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr late)) le_rfl
    · intro P hd
      by_cases he : 0 < c.ell P
      · have early : 0 ≤ c.lag (g.time dst) P :=
          sub_nonneg.mpr ((g.stamp he (g.fan.inside_subset_cover dst hd)).1.resolve_left
            (by linarith only [fast,ha,g.time_bounds src]))
        refine max_le_max ?_ le_rfl
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ ha).mpr
        have pay := mul_le_mul_of_nonneg_right
          (show p.a/2 ≤ g.time dst - t by unfold t; linarith only [fast,rates p]) he.le
        rw [c.lag_sep t (g.time dst)]
        linarith only [pay,early]
      exact max_le ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt he)).trans
        (le_max_right ..)) (le_max_right ..)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
