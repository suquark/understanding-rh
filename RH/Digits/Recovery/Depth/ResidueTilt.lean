module
public import RH.Digits.Recovery.Depth.ResidueRate
import RH.Tactics.Pulse

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Rate
open OAI.NumberTheory.Transcendence.Tensor Params
open scoped RealInnerProductSpace
variable {q d h : ℕ} {p : Params q} {P : Plane}

def left (u b : ℝ) (P : Plane) := max (u * (b * P 0-P 1)) 0
def right (v a : ℝ) (P : Plane) := max (v * (P 1-a * P 0)) 0

theorem left_closed (u b : ℝ) : View.Knows.OnCell (left u b) := by
  refine ⟨Cell.seg !₂[u*b,-u],funext fun P => ?_⟩
  simp [left,Cell.support_seg,PiLp.inner_apply,Fin.sum_univ_two]
  congr 1
  ring

theorem right_closed (v a : ℝ) : View.Knows.OnCell (right v a) := by
  refine ⟨Cell.seg !₂[-v*a,v],funext fun P => ?_⟩
  simp [right,Cell.support_seg,PiLp.inner_apply,Fin.sum_univ_two]
  congr 1
  ring

theorem span_bound (hh : h ≤ 3*p.k) (hd : 0 < d) (P : Plane) :
    span p d h P ≤ p.W * ‖P‖ := by
  have bound : 2*(p.k:ℝ) ≤ p.W := by pulse_bound p
  have nn := (Nat.cast_nonneg (α:=ℝ) p.k).trans (top_ge hh)
  exact max_le ((mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (PiLp.norm_apply_le P 0)) (div_nonneg nn (by positivity))).trans
      (mul_le_mul_of_nonneg_right ((slope_le p h d hd).trans bound) (norm_nonneg _)))
    (mul_nonneg p.W_pos.le (norm_nonneg _))

private theorem bound {u b : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 4*p.k/p.g) (hb : |b| ≤ p.U) (P : Plane) :
    |u * (b * P 0-P 1)| ≤ p.W * ‖P‖ := by
  rw [abs_mul, abs_of_nonneg hu]
  refine (mul_le_mul (d := p.U * ‖P‖ + ‖P‖) hu' ((abs_sub _ _).trans ?_)
    (abs_nonneg _) (by have := p.g_pos; positivity)).trans ?_
  · exact add_le_add (show |b * P 0| ≤ p.U * ‖P‖ by
      rw [abs_mul]
      exact mul_le_mul hb (PiLp.norm_apply_le P 0) (abs_nonneg _) p.U_pos.le)
      (show |P 1| ≤ ‖P‖ from PiLp.norm_apply_le P 1)
  · rw [← add_one_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by pulse_bound p) (norm_nonneg _)

theorem left_bound {u b : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 4*p.k/p.g) (hb : |b| ≤ p.U) (P : Plane) :
    left u b P ≤ p.W * ‖P‖ :=
  max_le ((le_abs_self _).trans (bound hu hu' hb P)) (mul_nonneg p.W_pos.le (norm_nonneg _))

theorem right_bound {v a : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 4*p.k/p.g) (ha : |a| ≤ p.U) (P : Plane) :
    right v a P ≤ p.W * ‖P‖ := by
  refine max_le ((le_abs_self _).trans ?_) (mul_nonneg p.W_pos.le (norm_nonneg _))
  rw [← neg_sub, mul_neg,abs_neg]
  exact bound hv hv' ha P

theorem left_back {u b : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 4*p.k/p.g)
    (hb : 0 ≤ b) (hP : P 0 ≤ 0) : left u b P ≤ p.Kcom.support P := by
  have k := p.Kcom.inner_le_support (x:=p.lowerSite) (Cell.mem_hull (by simp [common])) P
  simp [lowerSite,PiLp.inner_apply,Fin.sum_univ_two] at k
  refine max_le ?_ (p.Kcom.support_nonneg P)
  by_cases e : 0 ≤ b * P 0 - P 1
  · have hW : 4*(p.k:ℝ)/p.g ≤ p.W := by pulse_bound p
    have hU := mul_le_mul_of_nonneg_right (hu'.trans hW) e
    have hT : 0 ≤ p.T := by pulse_bound p
    linarith only [hU,k,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.W_pos.le hT) hP,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.W_pos.le hb) hP]
  · exact (mul_nonpos_of_nonneg_of_nonpos hu (le_of_not_ge e)).trans (p.Kcom.support_nonneg P)

def upper (p : Params q) (c : ℝ) (i : p.Bin) : Prop :=
  match i with
  | .low => False
  | .mid j => c ≤ p.fan.cut j.castSucc
  | _ => True

private theorem inner_x : ⟪p.fan.x, P⟫ = P 0 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

private theorem inner_y : ⟪p.fan.y, P⟫ = P 1 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

theorem side {w : p.Bin} (hw : w.reg) (i : p.Bin) (hi : P ∈ i.sector) :
    (upper p w.lo i ∧ (P 0 ≤ 0 ∨ w.lo * P 0 ≤ P 1)) ∨
    (¬ upper p w.lo i ∧ P 1 ≤ w.lo * P 0) := by
  cases i <;> simp only [Bin.sector, Fan.inside, Set.mem_ofPred_eq,inner_x,inner_y] at hi
  case back => exact .inl ⟨trivial, .inl hi.le⟩
  case high =>
    exact .inl ⟨trivial,.inr ((mul_le_mul_of_nonneg_right
      (hw.lo_lt_hi.le.trans hw.hi_le_U) hi.1.le).trans (by rw [cut_last] at hi; exact hi.2.le))⟩
  case low =>
    rw [cut_zero] at hi
    exact .inr ⟨id, hi.2.le.trans (mul_le_mul_of_nonneg_right hw.neg_U_le_lo hi.1.le)⟩
  case mid j =>
    rcases le_or_gt w.lo (p.fan.cut j.castSucc) with e | e
    · exact .inl ⟨e,.inr ((mul_le_mul_of_nonneg_right e hi.1.le).trans hi.2.1.le)⟩
    refine .inr ⟨not_le.mpr e, hi.2.2.le.trans (mul_le_mul_of_nonneg_right ?_ hi.1.le)⟩
    cases w with
    | mid l =>
      exact p.fan.mono (show j.succ ≤ l.castSucc from
        Nat.succ_le_of_lt (show j.castSucc < l.castSucc from
          lt_of_not_ge fun h => e.not_ge (p.fan.mono h)))
    | _ => contradiction

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Rate
