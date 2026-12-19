module
public import RH.Digits.Residues.Costs.ResidueCeiling
import Mathlib.Tactic.Linarith

/-! A single lower comparison works against every lift of a shared
residue table. Each copy count n is positive, so 0 < 1/n ≤ 1. -/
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

theorem Paired.paid (l pool : List (Sample p)) (f : ExactPrice.Lin ExactPrice.Issue.Reading)
    (r : ExactPrice.Amount) (hr : 0 < r.val)
    (good : ∀ᶠ z in G, ∃ a ∈ l, f.eval (Claim.old w (D.old z)) ≤
      a.net (D.sheet.val z) + 3*r.val) :
    ∀ᶠ k in atTop, ExactPrice.RationalOnly.exclude (Sample.alarm f r l pool)
        (ExactPrice.RationalOnly.prefixAt k) = true := by
  apply ExactPrice.RationalOnly.detected w (Z := Z)
  rw [← D.recover, eventually_map]
  have caps : ∀ᶠ z in G, ∀ b ∈ pool,
      D.sheet.val z b.name ≤ (D.old z).H (RationalRead.seen w b.lift.code) + r.val :=
    (eventually_all_finite pool.finite_toSet).mpr fun b _ => D.cap w b.lift hr
  filter_upwards [good, caps] with z win cap
  rw [ExactPrice.RationalOnly.holdsAt, ExactPrice.Test.rename_ok]
  apply (Sample.clear f r l pool (Claim.old w (D.old z))).mpr
  obtain ⟨a, ha, low⟩ := win
  refine ⟨a, ha, ?_⟩
  intro b hb same
  have upper := mul_le_mul_of_nonneg_left (cap b hb) a.ft.1.le
  have loss := mul_le_of_le_one_left hr.le a.ft.2
  rw [Sample.net, same] at low
  rw [Sample.amount]
  linarith only [low, upper, loss, hr]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
