module
public import RH.Bounds.Assembly.DemandPocket
public import RH.Digits.Residues.Survey.ResidueSample
import Mathlib.Tactic.Linarith

/-! A single lower comparison works against every lift of a shared
residue table. Positivity of 1/n is the only order property required. -/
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

variable (w : ℚ ≃+* K)

theorem Paired.cap (b : ExactPrice.Residue.Lift p) {e : ℝ} (he : 0 < e) :
    ∀ᶠ z in G, D.sheet.val z b.name ≤ (D.old z).H (RationalRead.seen w b.code) + e := by
  rw [← b.lower ρ,← b.upper w j]
  exact D.under _ _ _ he

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
