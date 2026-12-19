module
public import RH.Digits.Corrections.Evaluate.ClockLeaf

/-! Each occurrence of a block can use its own split. The total
number of calls is the number of block leaves. This fits the original
budget, even when two summands read the same input and letter. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
open Fan.IntegerPad Birth NumberField Realization Real
variable {C : Type} [DecidableEq C] [Fintype C]
    {K : Type} [Field K] [NumberField K] [IntegralChart K]
    {p : Params} {hold : (T : State) → C → (T.E → 𝓞 K) → Prop}
    {split : Program (C → ℤ)} {η : ℝ}

variable {a b : Expr C (Letter p.B)}

theorem add (hη : 0 ≤ η) (ia : Computes p hold split η a)
    (ib : Computes p hold split η b) : Computes p hold split η (.add a b) := by
  intro h hh hbudget S ls x hl hx
  have hab := charge_add p hη h a b
  have ha := exp_le_exp.mp ((le_add_of_nonneg_right (exp_pos _).le).trans hab)
  have hb := exp_le_exp.mp ((le_add_of_nonneg_left (exp_pos _).le).trans hab)
  rw [Expr.leaves,Nat.cast_add,add_mul]
  refine (ia hh (ha.trans hbudget) S ls x hl hx).follow (q:=run split b)
    (mid:=encode (K:=K)) (fun s _ => s) (· + ·) (· + ·) ?_ le_rfl ?_
  · intro u v
    funext i
    exact (map_add (chartIntegral K) (u i) (v i)).symm
  intro T f y hy
  refine (ib hh (hb.trans hbudget) T (fun l => ls l ∘ f) (x ∘ f)
    (fun l _ => hl l _) (fun _ c => hx _ c)).weaken ?_
  rintro U g z ⟨hw,hvrun⟩
  obtain ⟨hu,hurun⟩ := hy U g
  exact ⟨fun i c => (hu i c).add_of_le (hw i c) hab, hurun.add hvrun⟩

theorem mul (hη : 0 ≤ η) (ia : Computes p hold split η a)
    (ib : Computes p hold split η b) : Computes p hold split η (.mul a b) := by
  intro h hh hbudget S ls x hl hx
  rw [charge_mul,add_comm (charge p η a),← add_assoc] at hbudget
  have hb := (le_add_of_nonneg_right (charge_nonneg p hη a)).trans hbudget
  rw [Expr.leaves,add_comm a.leaves,Nat.cast_add,add_mul]
  refine (ib hh hb S ls x hl hx).follow (q:=run split a)
    (mid:=encode (K:=K)) (fun s v => (s.1,v)) (fun _ v => v) (fun _ v => v)
    (fun _ _ => rfl) le_rfl ?_
  intro T f y hy
  refine (ia (add_nonneg hh (charge_nonneg p hη b)) hbudget T (fun l => ls l ∘ f) y
      (fun _ _ => hl _ _) (hy T (.id T)).1).weaken ?_
  rintro U g z ⟨hz,hzrun⟩
  rw [charge_mul,add_comm (charge p η a),← add_assoc]
  exact ⟨hz,hzrun.mul (hy U g).2⟩

theorem run_ok (hs : Splitter p hold split) (hη : 0 ≤ η)
    (e : Expr C (Letter p.B)) : Computes p hold split η e := by
  induction e with
  | diag z keep => exact diagonal z keep
  | block dst src l => exact block hs hη dst src l
  | add _ _ ia ib => exact add hη ia ib
  | mul _ _ ia ib => exact mul hη ia ib

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
end
