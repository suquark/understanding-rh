module
public import RH.Digits.Residues.Survey.ResiduePresent
public import RH.Digits.Residues.Costs.ResidueCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the printed coefficient modulo p and the given approximation to the scalar shift. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Certified.RationalRead.Sparse
open ExactPrice ExactPrice.Residue
namespace SectorSchema.Raw
open RationalOnly Issue RationalRead PriceDescent DigitLabels Offset.Columns NumberField
open PriceDescent.Window Graded

attribute [local implicit_reducible] Bose.map

namespace Fits
open Thermal.Witness

variable {L X : Type} [Finite L] [Finite X]
    {K : Subfield ℂ} [NumberField K]
    {Z : Kit K} {j : 𝓞 ℚ →+* K} {p : ℕ} [Fact p.Prime] {ρ : 𝓞 ℚ →+* ZMod p}
    {Ω : Type*} {G : Filter Ω} (D : Paired Z j ρ G)
    {T : Bose (𝓞 ℚ) L X} {t : ℝ} {b : Raw L X T.I} (h : Fits T t b)

theorem reading (δ : Slot X T.I → Amount) (r : ((T.map ρ).graded t 1).LiveTest)
    (c e : ℝ) (he : |(δ r.val).val - ((T.graded t 1).score r.val.2 / r.val.1 - c)| ≤ e) :
    let n := r.val.1
    let d := r.val.2
    let A := (T.map ρ).graded t 1
    let V := A.sectorView n d
    let U := A.sector n d
    let s := h.record ρ δ r
    ∀ᶠ z in G, (D.sheet.toFamily.real V.layout (V.expand U) z + (T.graded t 1).score d) / n - c ≤
      s.net (D.sheet.val z) + e := by
  intro n d A V U s
  have lo := Rows.residue _ _ _ _ _ (h.shows n d) (h.record_code ρ δ r)
    D.sheet.toFamily ρ U (h.reduced ρ n d)
  have eq : (s.factor:ℝ) = 1/n := by simp [s,n,record,Sample.factor]
  filter_upwards [lo] with z hz
  change D.sheet.val z s.name = D.sheet.toFamily.real V.layout (V.expand U) z at hz
  rw [Sample.net,eq,hz]
  let u := D.sheet.toFamily.real V.layout (V.expand U) z
  let a := (T.graded t 1).score d
  change (u + a) / n - c ≤ 1/(n:ℝ) * u + (δ r.val).val + e
  rw [show (u+a)/n-c = 1/(n:ℝ)*u + (a/n-c) by ring]
  change |(δ r.val).val - (a/n-c)| ≤ e at he
  linarith only [(abs_le.mp he).1]

end Fits
end SectorSchema.Raw
end
