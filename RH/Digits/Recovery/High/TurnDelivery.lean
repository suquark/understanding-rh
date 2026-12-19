module
public import RH.Digits.Recovery.High.TurnProduce
public import RH.Digits.Recovery.High.TwoSeeds

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
open Birth NumberField
variable {K : Type} [Field K] [NumberField K] {n C : ℕ}
public section

theorem send [IntegralChart K] {S : State} {q m : ℕ}
    {o : Sig n S.E (𝓞 K)} {bank : SeedBank K n S.E}
    {X W E : Type} (a : Sheet X W E n) (d : DigitLabels.Data E)
    (u : S.E ≃ E) (i : X ≃ bank.X) (j : W ≃ bank.W)
    (link : a.Links bank u i j) (view : Fan.IntegerPad.Displays d u S.view)
    (h : bank.SeenRaw q m C S.view o)
    (hq : 1 ≤ (q : ℝ)) (hm : 1 ≤ m) (hl : 1 ≤ Real.log m)
    {B : ℝ} (sp : ∀ {h}, 0 ≤ h → h ≤ B^4 →
      ∀ {E : Type} [Finite E] (x : E → 𝓞 K), (∀ e, WidthLE (x e) h) →
        ∃ P : Fan.Pad K B h, (∀ e g, x e - P.rep g ∈ P.box) ∧ Fan.Pad.Prints K P x ∧
          (∀ z, P.integerKey z = chartIntegral K z))
    (hB : 10000 ≤ B)
    (bound : splitZ m bank.M ≤ B)
    {H : ℝ} (hl0 : 0 ≤ H) (hw : H ≤ B)
    (hx : ∀ i j e, WidthLE (bank.x i j e) H)
    (hc : H + 1000 * Real.log B ≤ Real.log m ^ (C + 2))
    {Bq : ℚ} (hBQ : (Bq:ℝ) = B) {Mq : ℚ} (hMQ : (Mq:ℝ) = bank.M) :
    ∃ (T : State) (f : Hom S T), Born f (n * ((Fintype.card bank.X : ℝ) * (1 / B^160))) ∧
      ∃ b : SeedBank K n T.E, b.M = bank.M ∧ b.Seen q m (C + 2) T.view (fun l ↦ o l ∘ f) ∧
        (finish a d Bq Mq).receipt T.view (fun l ↦ o l ∘ f) b := by
  obtain ⟨T,f,hf,b,cap,seen,v,x,w,disp,_,link⟩ :=
    observed_one_cut a d u i j link view h hq hm hl sp hB bound hl0 hw hx hc hBQ hMQ
  exact ⟨T,f,hf,b,cap,seen,v,x,w,disp,link,link.total_eq seen⟩

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
