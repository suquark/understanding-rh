module
public import RH.Digits.Corrections.Evaluate.ClockBranches

/-! The root of a job reads one anchor. It splits that value, applies
the clock formula, then adds the entries at the requested end cells. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
open Fan.IntegerPad Birth NumberField Realization Real
variable {C : Type} [DecidableEq C] [Fintype C]
    {K : Type} [Field K] [NumberField K] [IntegralChart K]
    {p : Params} {hold : (T : State) → C → (T.E → 𝓞 K) → Prop}
    {split : Program (C → ℤ)} {η : ℝ}

theorem evaluate (ready : Splitter p hold split)
    {t : C → ℝ} {e : Expr C (Letter p.B)} (he : IsCorrection p t e)
    (ends : Finset C) (hcard : (Fintype.card C:ℝ) ≤ exp ((p.B:ℝ)^4))
    (hη : 0 ≤ η) (hη' : η ≤ (p.B : ℝ)^402) (S : State)
    (ls : Letter p.B → S.E → 𝓞 K) (y : S.E → 𝓞 K)
    (hl : ∀ l i, WidthLE (ls l i) ((p.B : ℝ)^3 + l.cost * η))
    (hy : ∀ i, WidthLE (y i) p.B) :
    Pass.Exec (final split e ends) (starts (S:=S) ls y) (chartIntegral K) p.tol
      (fun T f r =>
        (∀ i, WidthLE (r i) (((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ)^200)) ∧
        Trace (hold T) (fun l => ls l ∘ f) (y ∘ f) e ends r) := by
  have init := ready S y (Nat.cast_nonneg _) (base_le_Q p) hy
  have bound := width_with_charge p hη he
  have budget := le_trans (le_add_of_nonneg_right (by positivity))
    (bound.trans (width_le_Q p hη hη'))
  have sum : ∀ _x v : C → 𝓞 K,
      (∑ i ∈ ends, encode v i) = chartIntegral K (∑ i ∈ ends, v i) :=
    fun _ v => (map_sum (chartIntegral K) v ends).symm
  refine (init.read Prod.snd (c:=starts (S:=S) ls y) (fun _ => rfl)).follow
    (q:=run split e) (mid:=encode (K:=K)) (fun a x => (a.1,x))
    (fun _ v => ∑ c ∈ ends, v c) (fun _ v => ∑ c ∈ ends, v c)
    sum (Realization.birth p he.leaves) ?_
  intro T f x hx
  refine (run_ok ready hη e (add_nonneg (Nat.cast_nonneg _) (overhead_nonneg p)) budget T
    (fun l => ls l ∘ f) x (fun _ _ => hl _ _) (hx T (.id T)).1).weaken ?_
  rintro U g z ⟨hz,hzrun⟩
  refine ⟨fun i => ?_,_,_,(hx U g).2,hzrun, by funext i; rw [Finset.sum_apply]⟩
  have hends : (ends.card:ℝ) ≤ exp ((p.B : ℝ) ^ 4) :=
    (Nat.cast_le.mpr (Finset.card_le_univ ends)).trans hcard
  exact (WidthLE.sum_of_card (fun c _ => hz i c) hends).mono bound

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
end
