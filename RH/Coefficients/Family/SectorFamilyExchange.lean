module
public import RH.Coefficients.Grading.SectorFamilyDiagonal
public import RH.Coefficients.Payments.SectorIntegral
public import RH.Coefficients.Payments.SectorCharge
public import RH.Coefficients.Exchange.Pressure
public import RH.Coefficients.Phase.Phase
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel
open PriceDescent.Window (Family)
open LocalData Graded Pressure.Exchange

variable {Ω : Type*} {G : Filter Ω} {R K L : Type} [CommRing R] [Field K]

def Comparison.turn {p : ℕ} {X : Type} (D : LocalData R K p) (T : Bose R L X) (M : SimpleMask) (n : ℕ)
    (c : ℝ) :=
  T.phaseSide (Score.shift (c * D.owe n) (D.loweredDual n M.head))
    (fun y => Score.shift (c * D.owe n) (D.loweredDual n (M.row y)))

def TapRadius (F : WRead G R K L) : Prop :=
  ∀ {X : Type} [Finite X] {T : Bose R L X} {a : Pair} {z : Signal R L X} {g : PL} {ρ h : ℝ},
    T.Read z g → 0 < ρ → (∀ x : Plane, ‖x‖ ≤ ρ → a.pl x < g x) → 0 < h →
    ∀ w, F.run (T.addTap a z) w ≤
      F.run (T.addTap ⟨a.site,a.b - h⟩ z) w + value G (h * (16 / ρ))

variable {p : ℕ} {t : ℝ} {P H : AbsoluteValue K ℝ} {D : LocalData R K p}
    [CharZero K] [Fact p.Prime] [Finite L] {X Y : Type} [Finite X] [Fintype Y]

omit [Fact p.Prime] in
/-- Head and side inequalities are opposite because each mask coefficient
is a phase coefficient times side multipliers divided by the head multiplier. -/
lemma exchange_return (cold : Family G H (id : Plane → Plane)) (hv : IsNonarchimedean H)
    (D : LocalData R K p) (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (b : Pair) (s : Y → Pair) (z : Signal R L X) (w : BoseWeight K L X)
    (ha : a.site = b.site) (hr : ∀ y, (r y).site = (s y).site)
    (head : ∀ k : ℕ, Real.log (H (D.coeff k)) ≤
      k * (a.b + b.b) / t)
    (side : ∀ y (k : ℕ), k * ((r y).b + (s y).b) / t ≤
      Real.log (H (D.coeff k))) :
    (cold.readout D.φ t hv).run (T.phaseSide b s) (D.phaseWeight z w) ≤
      (cold.readout D.φ t hv).run (T.maskSide a r z) (BoseWeight.rename Sum.inl w) := by
  refine cold.diagonal_rev hv (D.phaseArray T t b s z w) (D.maskArray T t a r z w) swap (D.multiplier) (D.multiplier_ne_zero)
    (D.pure_multiplier _) ?_ rfl (D.array_exchange _ _ _ _ _ _ _ _) ?_
  · exact degreeView_swap (fun _ => rfl) (fun _ => rfl) hr (fun _ => ha)
  · refine forall_maskDegree fun d j k => ?_
    rw [swap_block,log_diagonal]
    have rows := Finset.sum_le_sum (s := Finset.univ) (fun y _ => side y (j y))
    have diff := D.array_score_diff T t a r b s z w d j k
    linarith only [head k,rows,diff]

lemma exchange_perturbed (hot : Family G P (id : Plane → Plane)) (ha : D.Scalar t P H)
    {δ : ℝ} (hd : D.unitCost t / 2 ≤ δ)
    (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (n : ℕ) (z : Signal R L X) (w : BoseWeight K L X) :
    (hot.readout D.φ t ha.ultra).run (T.maskSide ⟨a.site, a.b - δ⟩ r z) (BoseWeight.rename Sum.inl w) ≤
      (hot.readout D.φ t ha.ultra).run (T.phaseSide (Score.shift (1 * D.owe n) (D.loweredDual n a)) (fun y => Score.shift (1 * D.owe n) (D.loweredDual n (r y))))
        (D.phaseWeight z w) + value G (D.unitCost t) := by
  refine hot.diagonal ha.ultra (D.phaseArray T t (Score.shift (1 * D.owe n) (D.loweredDual n a)) (fun y => Score.shift (1 * D.owe n) (D.loweredDual n (r y))) z w)
    (D.maskArray T t ⟨a.site, a.b - δ⟩ r z w) swap (D.multiplier) (D.pure_multiplier _)
    ?_ ?_ (D.array_exchange _ _ _ _ _ _ _ _) ?_
  · exact le_of_eq (degreeView_swap (fun _ => rfl) (fun _ => rfl)
      (fun y => (D.loweredDual_site n (r y)).symm) (fun _ => (D.loweredDual_site n a).symm))
  · exact le_refl _
  refine forall_maskDegree fun d j k _ => ?_
  rw [swap_block, log_diagonal, ← sub_le_iff_le_add', add_sub_right_comm,
    array_score_diff]
  have hr : (∑ y, Real.log (P (D.coeff (j y)))) ≤
      ∑ y, j y * ((r y).b + (Score.shift (1 * D.owe n) (D.loweredDual n (r y))).b) / t := by
    refine Finset.sum_le_sum fun y _ => ?_
    simp only [Score.shift_b,one_mul,owe,loweredDual, Pair.dual_b, Pair.add_b]
    linear_combination ha.coeff_max (j y)
  simp only [Score.shift_b,one_mul,owe,loweredDual, Pair.dual_b, Pair.add_b] at hr ⊢
  have cap := (ha.log_coeff_unit k).trans (add_le_add_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg k)) ha.pos.le) _)
  linear_combination hr + cap

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
