module
public import RH.Digits.Corrections.Expansion.DemandPairBits
public import RH.Digits.Corrections.Expansion.DemandPairMerge
public import RH.Bounds.Cold.PairedPay
public import RH.Digits.Corrections.Expansion.FinishObs
import all RH.Digits.Corrections.Expansion.FinishObs

import RH.Digits.Labels.ReadEquiv
import RH.Digits.Labels.CenteredPrice
public import Mathlib.NumberTheory.NumberField.Basic

import RH.Digits.Recovery.Circuits.Square
import RH.Digits.Recovery.Circuits.Ops
import RH.Digits.Recovery.Lower.Bank

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor
open Certified Certified.Watch PriceDescent.Window Filter

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {Ω : Type*} {G : Filter Ω} {J : Ice G (ZMod Q.q)} {C n : ℕ} {s : Scale Q.q sa}
  {F : Type} [Field F] (Z : Kit F)

namespace Batch
variable (b : Batch Q s C n)

lemma balance_pair (d : Digit s)
    (h : J.balance Q d b.base.view b.o (J.center b.base.view) (n * (3 / d.R)))
    (pads : ∀ᶠ u in G, J.center b.bits.freshPlus u = J.center b.bits.fresh u + charge b.bits.low)
    {T : State} {f : Hom b.start T} (hf : Born f (n * (1 / d.R))) :
    J.balance Q d (T.view.withLows (b.lows f)) (fun i => b.o i ∘ b.back f)
      (fun u => J.center T.view u + charge (b.lows f)) (n * (4 / d.R)) := by
  have start : J.balance Q d (b.start.view.withLows b.bits.low)
      (fun i => b.o i ∘ Prod.fst)
      (fun u => J.center b.start.view u + charge b.bits.low) (n * (3 / d.R)) := by
    rw [b.bits.withLows_eq]
    let x (e : b.base.E) (i : Fin n) := Q.res (b.o i e)
    unfold Ice.balance at h ⊢
    filter_upwards [h,pads,J.center_prod b.base.view b.bits.fresh,J.center_prod b.base.view b.bits.freshPlus,
      J.maskCost_prod_fst b.base.view b.bits.freshPlus x
       (scaleSites (ReadFrame.atDepth s.N).shares d.τ)] with u q a l r t
    change _ + _ * (J.center (b.base.view.prod b.bits.fresh) u + _ - _) ≤
      J.maskCost (b.base.view.prod b.bits.freshPlus) (fun z => x z.1) _ u + _
    rw [l,r,a,t]
    dsimp [x]
    linarith only [q]
  have h' := Ice.balance_extend hf b.reads (charge b.bits.low) start
  rw [show (n:ℝ) * (3 / d.R) + n * (1 / d.R) = n * (4 / d.R) by ring] at h'
  exact h'

def signal (d : Digit s) {T : State} (f : Hom b.start T)
    (x : T.E → b.bank.W → Fin n → 𝓞 K) : Sig n T.E (𝓞 K) :=
  fun i => Q.step d.j • (b.o i ∘ b.back f) -
    ∑ a, scramble (b.bank.perm a ∘ b.back f) (fun j e => x e a j) i

lemma measured (grid : DigitLabels.Printed b.start.view)
    (d : Digit s) (hd : ¬ d.low)
    (scale : b.bank.M = d.R ^ 210)
    (margin : Q.C + (Real.log d.R) ^ C + Real.log 2 ≤ (Real.log d.R) ^ (D C))
    (height : ∀ i e, WidthLE (b.o i e) ((Real.log d.R) ^ C))
    (h : DigitFee d n J → J.balance Q d b.base.view b.o (J.center b.base.view) (n * (3 / d.R)))
    (budget : Direct.WindowCost.extraCost Z J b.base.view (n * (3 / d.R)))
    (pads : ∀ᶠ u in G, J.center b.bits.freshPlus u = J.center b.bits.fresh u + charge b.bits.low)
    {T : State} (f : Hom b.start T) (hf : Born f (n * (1 / d.R)))
    (x : T.E → b.bank.W → Fin n → 𝓞 K)
    (hx : ∀ a j, Correct Q d b.sz.B T.view (b.lows f)
        (b.bank.w a j ∘ b.back f) (fun e => x e a j)) :
    FiniteDigit Q (D C) d T.view (b.lows f) (fun i => b.o i ∘ b.back f) (b.signal d f x) J ∧
      Direct.WindowCost.extraCost Z J T.view (n * (4 / d.R)) := by
  have budget' : Direct.WindowCost.extraCost Z J T.view (n * (4 / d.R)) := by
    have ready : Direct.WindowCost.extraCost Z J b.start.view (n * (3 / d.R)+0) :=
      budget.prod (Direct.WindowCost.noCharge (Direct.WindowCost.pads Z J b.bits.copies))
    refine (ready.follow (Direct.WindowCost.cuts Z J hf.path)).mono ?_
    rw [add_zero,← mul_add,← add_div,show (3:ℝ)+1=4 by norm_num]
  refine ⟨?_,budget'⟩
  have base_le : b.base.center.comap (b.back f) ≤ T.center :=
    fun _ _ _ h => ⟨b.base_le f h, fun hs => congrArg (b.back f) (h.2 hs)⟩
  let points : LowPoints s.L (b.lows f) := {
    order := b.bits.order
    points k := b.bank.xGrid k.1
    speed _ := ((s.m:ℚ) * d.sizeQ ^ 210) ^ 40
    hull k := by rw [b.valid.x_exact]; exact b.bits.low_cell k
    height k := by
      rw [lows, Low.v_comap, b.bits.low_v]
      change _ = ((s.m:ℝ)*b.bank.M)^40
      push_cast
      rw [scale,d.cast_size]
    rule k := .fixed (b.bits.bands k)
    digits_ok _ _ k := b.bits.band_eq k
  }
  refine merge_exact (hf.onGrid grid) points b.sz d hd margin (fun i e => height i _) _
    (b.valid.pull base_le)
    (fun a j e => x e a j)
    hx
    (b.bits.lowOK.pull (f := f) (fun _ _ _ h => (f.map h).1))
    (fun paid => b.balance_pair d (h paid) pads hf)

end Batch
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
