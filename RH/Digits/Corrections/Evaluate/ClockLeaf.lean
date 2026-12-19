module
public import RH.Digits.Corrections.Evaluate.ClockRun

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
open Fan.IntegerPad Birth NumberField Realization Real
variable {C : Type} [DecidableEq C] [Fintype C]
    {K : Type} [Field K] [NumberField K] [IntegralChart K]
    {p : Params} {hold : (T : State) → C → (T.E → 𝓞 K) → Prop}
    {split : Program (C → ℤ)} {η : ℝ}

theorem diagonal (z : ℤ) (keep : C → Bool) :
    Computes p hold split η (.diag z keep) := by
  intro h _ _ S ls x _ hx
  rw [Expr.leaves,Nat.cast_zero,zero_mul]
  refine Pass.single_ok _ (fun i c => (if keep c then z else 0) • x i c) ?_ le_rfl ?_
  · intro i
    funext c
    exact (map_zsmul (chartIntegral K) _ _).symm
  intro T f
  refine ⟨fun i c => ?_, .diag ..⟩
  rw [Function.comp_apply,zsmul_eq_mul,add_comm]
  exact (WidthLE.intCast (charge_diag p η z keep c)).mul (hx _ _)

omit [Fintype C] in
private theorem select_ok (i : C) (y : C → 𝓞 K) :
    select i (encode y) = encode (Pi.single i (y i) : C → 𝓞 K) := by
  funext j
  by_cases h : j = i <;> simp [encode,select,h]

theorem block (ready : Splitter p hold split) (hη : 0 ≤ η)
    (dst src : C) (l : Letter p.B) :
    Computes p hold split η (.block dst src l) := by
  intro h hh hb S ls x hl hx
  rw [Expr.leaves,Nat.cast_one,one_mul]
  rw [charge_block,← add_assoc] at hb
  have one := ready S (ls l * fun i => x i src) (by positivity)
    ((le_add_of_nonneg_right (overhead_nonneg p)).trans hb)
    (fun i => by rw [add_comm]; exact (hl _ _).mul (hx _ _))
  have same (i : S.E) : multiply src l (operands (S:=S) ls x i) =
      chartIntegral K ((ls l * fun i => x i src) i) := by
    exact (map_mul (chartIntegral K) (ls l i) (x i src)).symm
  refine (one.read (multiply src l) same).write (select dst)
    (fun z => Pi.single dst (z dst)) (select_ok dst) ?_
  intro T f y hy
  obtain ⟨hw,hs⟩ := hy
  refine ⟨fun i c => ?_,?_⟩
  · rw [charge_block,← add_assoc]
    simp only [Function.comp_apply,Pi.single_apply]
    split
    · exact hw i dst
    · exact .zero
  · have e : Function.swap ((fun v => (Pi.single dst (v dst) : C → 𝓞 K)) ∘ y) =
        Pi.single dst (Function.swap y dst) := by
      ext c i
      by_cases h : c = dst <;> simp [h,Function.swap]
    rw [e]
    exact .block hs

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
end
