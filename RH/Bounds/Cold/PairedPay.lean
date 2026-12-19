module
public import RH.Bounds.Cold.PairedExtension
public import RH.Digits.Recovery.Signals.LabelFresh
public import RH.Digits.Recovery.High.Bank
public import RH.Digits.Recovery.Lower.Bank
public import RH.Digits.Comparison.FrameExistence
public import RH.Digits.Labels.MaskConvexity
public import RH.Digits.Arithmetic.Defs
public import RH.Digits.Labels.Mask
public import RH.Digits.Labels.Read
public import RH.Digits.Comparison.Aperture
public import RH.Digits.Comparison.DigitIndex

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes NumberField OAI.NumberTheory.Transcendence.Tensor Filter PriceDescent.Window Birth
open Certified Certified.Watch
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] [NumberField K]
  {sa : ScaleParams} {Q : DigitPrime K} {s : Scale Q.q sa} {d : Digit s}
    {J : Ice G (ZMod Q.q)} {n : ℕ} {a b : ℝ}

namespace PriceDescent.Window.Ice
lemma balance_mono {E : Type} [Finite E] {V : View Plane E}
    {o : Fin n → E → 𝓞 K} {L : Ω → ℝ}
    (h : J.balance Q d V o L a) (e : a ≤ b) :
    J.balance Q d V o L b :=
  h.mono fun _ t => t.trans (add_le_add le_rfl e)

lemma balance_extend {S T : State} {f : Hom S T}
    {o : Fin n → S.E → 𝓞 K}
    (hf : Born f b) (W : View Plane S.E) (c : ℝ)
    (h : J.balance Q d (S.view ⊔ W) o (fun u => J.center S.view u + c) a) :
    J.balance Q d (T.view ⊔ W.comap f) (fun i ↦ o i ∘ f)
      (fun u => J.center T.view u + c) (a + b) := by
  let t := scaleSites (ReadFrame.atDepth s.N).shares d.τ
  let x (e : S.E) (i : Fin n) := Q.res (o i e)
  unfold balance at h ⊢
  filter_upwards [h,J.path_compare_read hf ⊥ W x t,J.path_compare_read hf W W x t]
    with u p l r
  simp only [View.comap_bot,sup_bot_eq] at l
  have hl := mul_le_mul_of_nonneg_left l d.τ_pos.le
  have hj := mul_le_mul_of_nonneg_left r (sub_nonneg.mpr d.τ_le_one)
  change _ ≤ J.maskCost (S.view ⊔ W) x t u + a at p
  change _ ≤ J.maskCost (T.view ⊔ W.comap f) (x ∘ f) t u + _
  unfold maskCost at p ⊢
  linear_combination p + hl + hj
end PriceDescent.Window.Ice

namespace Resonance
structure PairSeedOn (Q : DigitPrime K)
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s)
    {E : Type} [Finite E] (V : View Plane E)
    {n : ℕ} (o : Sig n E (𝓞 K)) (J : Ice G (ZMod Q.q)) : Prop where
  listed : DigitLabels.Printed V
  balance : DigitFee d n J → J.balance Q d V o (J.center V) (n * (3 / d.R))
  height (i : Fin n) (e : E) : WidthLE (o i e) (Real.log d.R ^ C)
  bank : ∃ S : SeedBank K n E, S.M = d.R^210 ∧ S.SeenAt Q.q s.m C (SeedBank.splitZ s.m S.M) V o

end Resonance

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
