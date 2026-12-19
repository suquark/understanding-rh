module

public import RH.Geometry.Integration.Angle
public import RH.Digits.Recovery.Lower.Budget

public noncomputable section

open ArcCost
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

lemma bill_nonneg (P : Plane) : 0 ≤ bill p P := le_max_right _ _

lemma bill_le (P : Plane) : bill p P ≤ p.c * q := by
  apply max_le
  · exact (sub_le_self _ (le_max_right ..)).trans
      (mul_le_mul_of_nonneg_left (taper_bdd p le_rfl) p.c_pos.le)
  · exact mul_nonneg p.c_pos.le (Nat.cast_nonneg _)

lemma bill_zero {P : Plane} (h : ‖P‖ ≤ 1) : bill p P = 0 := by
  have ht : taper p 0 (P 0) = 0 := by
    refine le_antisymm (le_of_not_gt fun t => ?_) (taper_nonneg p)
    have b : P 0 ≤ 1 := (le_abs_self _).trans ((PiLp.norm_apply_le P 0).trans h)
    exact (taper_pos p t).1.not_ge (by simpa only [add_zero] using b)
  unfold bill seed yWall
  rw [ht, mul_zero, max_eq_right (sub_nonpos.mpr (le_max_right ..))]

lemma bill_lipschitz :
    LipschitzWith ⟨p.c * p.B ^ 4 + (p.T+2),by have := p.c_pos; have := p.T_pos; positivity⟩
      (bill p) := by
  have h (i : Fin 2) : LipschitzWith 1 (fun P : Plane => P i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
    exact PiLp.norm_apply_le (x-y) i
  have e := (lipschitzWith_smul p.c).comp ((taper_lipschitz p 0).comp (h 0))
  have w := (((h 0).add (h 1)).max
    (((lipschitzWith_smul (-p.T)).comp (h 0)).sub (h 1))).max (.const 0)
  refine ((e.sub w).max (.const 0)).weaken ?_
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_max, NNReal.coe_add, NNReal.coe_zero, NNReal.coe_one, NNReal.coe_mul,
    mul_one, coe_nnnorm, norm_neg, Real.norm_of_nonneg p.c_pos.le, Real.norm_of_nonneg p.T_pos.le]
  have := p.c_pos
  have := p.T_pos
  change max (p.c * (p.B ^ 4 * 1) + max (max (1 + 1) (p.T + 1)) 0) 0 ≤
    p.c * p.B ^ 4 + (p.T + 2)
  rw [mul_one]
  rw [max_le_iff]
  constructor
  · exact add_le_add le_rfl (max_le (max_le (by linarith) (by linarith)) (by linarith))
  · positivity

lemma bill_pieces (r : ℝ) : Pieces (fun P => bill p (r • P)) := by
  obtain ⟨s,h,a,b,he⟩ := p.psi_isMax
  let x := (Pair.mk !₂[r,0] 0).pl
  let y := (Pair.mk !₂[0,r] 0).pl
  let g := s.sup' h (fun i => a i • x + PL.const (b i))
  let z := g ⊓ (p.B^4) • ((x - PL.const 1) ⊓ (PL.const q - x)) ⊔ 0
  let j := (x + y) ⊔ ((-p.T) • x - y) ⊔ 0
  convert Pieces.pl ((p.c • z - j) ⊔ 0) using 1
  funext P
  simp [bill,seed,yWall,taper,he,j,z,g,x,y,Pair.apply_def,plane_inner]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
