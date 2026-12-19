module
public import RH.Digits.Corrections.Evaluate.ClockJob
public import RH.Digits.Corrections.Expansion.DemandPairJobs
public import RH.Digits.Recovery.Low.PairedPulse
public import RH.Digits.Corrections.Expansion.TurnMasks
public import RH.Digits.Corrections.Expansion.UpgradeOn
import all RH.Digits.Corrections.Expansion.UpgradeOn
import RH.Digits.Corrections.Expansion.Result

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor
open Certified Certified.Watch PriceDescent.Window Filter
variable {K : Type} [Field K] [NumberField K] [IntegralChart K] {Q : DigitPrime K} {sa : ScaleParams}
  {F : Type} [Field F] (Z : Kit F)

theorem Batch.issue {s : Scale Q.q sa} {C n : ℕ} (b : Batch Q s C n)
    {X W : Type} (r : SeedBank.Run X W n)
    (sent : r.receipt b.base.view b.o b.bank) (spec : b.bits.Specified b.bank.xGrid)
    (rep : ZMod Q.q → ℤ) (rp : ∀ z, rep z = chartIntegral K (Q.repOne z)) :
    let t := BitDeck.make Q.q b.p.m b.p.B s.b rep r.sheet
    ∃ (u : b.base.E ≃ r.E) (ix : X ≃ b.bank.X) (iw : W ≃ b.bank.W)
      (iy : t.Y ≃ b.bits.Bit) (v : b.bits.Fresh ≃ t.Fresh),
        Fan.IntegerPad.Displays r.data u b.base.view ∧ r.sheet.Links b.bank u ix iw ∧
          t.Links b.bits u ix iy v := by
  obtain ⟨u,ix,iw,hg,packet,_⟩ := sent
  obtain ⟨iy,v,bit⟩ := spec.run r.sheet u ix packet.grid_eq packet.x_eq rep rp
  exact ⟨u,ix,iw,iy,v,hg,packet,bit⟩

set_option exponentiation.threshold 512 in
theorem issued_high {Ω : Type*} {G : Filter Ω} (J : Ice G (ZMod Q.q))
    (price : PriceAt Q J) (hq : 1000000 ≤ Q.q) {U V : ℕ} (hU : widthCoordCost K ≤ U)
    (hV : Initial.height Q ≤ V) (s : Scale Q.q sa)
    (hb : clockCut Q U V sa.J ≤ s.b)
    (d : Digit s) (hR : (pulseCut K Q.q U V:ℝ) ≤ d.R) (hd : ¬ d.low) (n : ℕ) (hn : 0 < n) :
    ∃ b : Batch Q s (exponent + 2) n,
      b.sz.B = jobWidth Q.q (Module.finrank ℚ K) V (exponent+2) (max Q.h (Fan.fieldCut K U)) s.m ∧
      (Fan.fieldCut K U : ℝ) ≤ Clock.Realization.Q b.p ∧ b.bank.M = d.R^210 ∧
      PairSeedOn Q (exponent+2) d b.base.view b.o J ∧
      Direct.WindowCost.extraCost Z J b.base.view (n*(3/d.R)) ∧
      (∀ᶠ w in G, J.center b.bits.freshPlus w = J.center b.bits.fresh w + charge b.bits.low) ∧
      (SeedBank.fromDigit Q d n).receipt b.base.view b.o b.bank ∧
      b.bits.Specified b.bank.xGrid := by
  let C := exponent + 2
  obtain ⟨_,seeds⟩ := paired_pulse Z Q J price hq hU hV s (max_le_iff.mp hb).1
  obtain ⟨T,o,seed,cheap,bank,fieldScale,valid,sent⟩ := seeds d hR hd n hn
  have hC : Q.C ≤ V := le_trans (by linarith only [Q.c_pos,Initial.height_ge Q]) hV
  obtain ⟨sz,large,eqB⟩ := size_spec Q hq hC s C _ (max_le_iff.mp hb).2
  obtain ⟨depth,hfield⟩ := max_le_iff.mp large
  let p := sz.params valid.M_lower valid.M_upper
  have small : p.B ^ 500 ≤ s.b := sz.B_small
  have hs : Q.h ≤ p.r := depth.trans (Nat.le_self_pow (by decide : 400 ≠ 0) sz.B)
  have field : (Fan.fieldCut K U : ℝ) ≤ Clock.Realization.Q p :=
    (Nat.cast_le.mpr hfield).trans (Clock.Realization.base_le_Q p)
  obtain ⟨oo⟩ := valid.labels
  obtain ⟨prepared,_,spec,paid⟩ := bits_thm_pair Ω K Q p sz.C_le hs rfl (Bits.expansion_from K hU hfield)
    C s.b small s.b_le_m valid.M_upper T.E T.view n bank.X oo valid.card_X bank.x bank.Ux
    (fun i => (bank.xGrid i).image ExactSites.point)
    (fun i => congrArg Cell.hull (valid.x_exact i)) bank.xGrid (fun _ => rfl)
    (fun a j e => (valid.width_x a j e).mono sz.width_le)
    valid.holds_x (walls valid)
  let b : Batch Q s C n := ⟨sz, T, bank, o, valid, prepared⟩
  exact ⟨b,eqB,field,fieldScale,seed,cheap,paid J,sent,spec⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
