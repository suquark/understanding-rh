module
public import RH.Digits.Recovery.High.PlanarRows
public import RH.Coefficients.FiniteCuts.Tables.AtPrime

/-! The clock hypotheses consist of a trace, a list of rows and ordinary
real inequalities on the low intervals. No test algebra is an input. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose Primes NumberField
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open Activation Activation.LowSensors Planar Clock Clock.Geometry Clock.Arithmetic

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
    {E : Type} {S : Sensors (𝓞 K) E} {v : FinPlace K}
    {ρ ℓ : ℝ} {rows : RowSet E (𝓞 K)} {p : Params}
    {γ : 𝓞 K} {m n : ℕ} {τ : Type} {a : τ → Low Q E}

/-- The comparison can check the explicit integer clock trace.
The same list of centres works for every label. -/
structure Recorded (j : Job p γ E) (r : E → 𝓞 K) (Q : DigitPrime K)
    (a : τ → Low Q E) (rows : RowSet E (𝓞 K)) (B : Band) where
  angles : Angles
  exactAngles : angles.Exact j.toPitch.frame
  walls : (Angles.sheet exactAngles).Bin → Cell
  edge : ∀ i P, P ∉ (Angles.sheet exactAngles).fan.inside i → p.Z * ‖P‖ ≤ (walls i).support P
  letters : ∀ i, Listed rows j.Ux (j.letter i)
  anchor : Listed rows j.Uy j.y
  expr : Expr (Angles.sheet exactAngles).Bin (Letter p.B)
  correct : IsCorrection p (Angles.sheet exactAngles).time expr
  trace : Trace (fun i x => Listed rows (walls i) x) j.letter j.y
    expr (Angles.sheet exactAngles).ends r
  source : Fin p.B → τ
  label : ∀ i, (a (source i)).x = j.low i
  cover : ∀ x ∈ B.carrier, ∃ i, ∀ y : ℝ, p.a/4 ≤ y → y ≤ 4*p.b →
    x*y ∈ (a (source i)).S.carrier ∧ 3/4 < (a (source i)).v*y

variable {B : Band} {j : Job p γ E} {r : E → 𝓞 K}

theorem Recorded.lower (h : Recorded j r Q a rows B)
    (depth : ∀ i, ∃ C, 1 ≤ C ∧ Depth S (a i) ρ C) (mem : ℓ ∈ B.carrier) :
    ∃ i, readAt S rows v ℓ ρ p.m 1 (j.low i)
      {P | ¬ (p.a/4 ≤ P 0 ∧ P 0 ≤ 4*p.b)} := by
  obtain ⟨i,hi⟩ := h.cover ℓ mem
  obtain ⟨C,hC,deep⟩ := depth (h.source i)
  refine ⟨i,?_⟩
  rw [← h.label]
  refine Test.mono (at_sensor (rows:=rows) (v:=v) (m:=p.m)
    deep hC (B.pos_of_mem mem)) ?_
  intro P no pair
  exact no (hi _ pair.1 pair.2)

variable [Fintype E] [Encodable E]

theorem Recorded.apply (h : Recorded j r Q a rows B)
    (depth : ∀ i, ∃ C, 1 ≤ C ∧ Depth S (a i) ρ C)
    (hγ : IsUnit (v.toWhole γ)) (mem : ℓ ∈ B.carrier) :
    readAt S rows v ℓ ρ p.m p.m (γ ^ p.d • (j.bit * j.y) - r) (ending j.toPitch.frame)ᶜ ∧
    readAt S rows v ℓ ρ p.m p.m r (outside j.toPitch.frame)ᶜ :=
  actual_clock j h.exactAngles h.edge h.letters h.anchor h.correct h.trace hγ (h.lower depth mem)

theorem FromRows.use {x : E → 𝓞 K} {F : Set Plane} (h : FromRows rows x F) :
    readAt S rows v ℓ ρ m m x F := by
  induction h with
  | @row u a ha =>
    have q := Stable.entry (entries S rows v m) (.inl ⟨(u,a),ha⟩)
    refine ⟨_,q,fun t ht z hz => ?_⟩
    change ⟪u,t⁻¹ • z⟫ ≤ 3/4
    have hp := (job (entries S rows v m) ℓ ρ).pos t ht
    rw [real_inner_smul_right,inv_mul_le_iff₀ hp]
    change Pair.pl ⟨u,0⟩ z ≤ 3*t/4 at hz
    simp only [Pair.pl_apply,Pair.apply_def,add_zero] at hz
    linarith
  | sum _ _ i j => exact i.add j
  | smul a _ i => exact i.smul a
  | mul _ _ g i j => exact i.mul j g
  | meet _ _ i j => exact i.meet j
  | mono _ g i => exact i.mono g
  | zero => exact readAt.zero

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
