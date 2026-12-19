module
public import RH.Bounds.Assembly.DemandPocket
public import RH.Bounds.Pullback.PullSweep
public import RH.Digits.Residues.Costs.ResiduePaid
public import RH.Digits.Residues.Survey.ResidueJoint
import Mathlib.Tactic.Linarith

/-! The finite list given by the cost inequality is used only for
termination. Every sufficiently late common table works. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows 
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
open Activation Activation.Extraction PriceDescent Window Panel
open ExactPrice.Residue
attribute [local implicit_reducible] Bose.map

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {p : ℕ} [Fact p.Prime] {ρ : 𝓞 ℚ →+* ZMod p}
    {Ω : Type*} {G : Filter Ω}

variable (D : Paired Z j ρ G)

open ExactPrice
variable (w : ℚ ≃+* K) {β : Type*}

theorem Paired.ready (levels : ℕ → List β)
    (large : ∀ i, ∀ᶠ n in atTop, i ∈ levels n)
    (A : Unified.Row K → ℝ) (B : β → Ω → ℝ)
    (sample : β → Sample p) (f : Lin Issue.Reading) (r : Amount) (hr : 0 < r.val)
    {c : ℝ} (h : Costs G (fun (_ : Unit) z => A (D.old z)) B c)
    (hf : ∀ᶠ x in plus Z, |f.eval (Claim.old w x) - (A x + -c)| ≤ r.val)
    (fit : ∀ i, ∀ᶠ z in G, B i z ≤ (sample i).net (D.sheet.val z) + r.val) :
    let s : Sweep p := ⟨f,r,fun m => (levels m).map sample⟩
    s.Ready := by
  intro s
  obtain ⟨t,ht⟩ := h () _ hr
  have all := (eventually_all_finset t).mpr (fun i _ => large i)
  unfold Sweep.Ready
  filter_upwards [all] with m cover
  intro pool
  have up := (eventually_all_finset t).mpr (fun i _ => fit i)
  have pull : Tendsto D.old G (plus Z) := D.recover.le
  apply D.paid w _ pool _ _ hr
  filter_upwards [ht,up,pull.eventually hf] with z hit cap a
  obtain ⟨i,hi,win⟩ := hit
  exact ⟨sample i,List.mem_map_of_mem (cover i hi),
    by linarith only [(abs_le.mp a).2,cap i hi,win]⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
