module
public import RH.Bounds.Assembly.DirectTransfer
public import RH.Digits.Residues.Survey.ResidueReadings
public import RH.Digits.Residues.Costs.ResidueShift

/-! The same length and both degree vectors survive reduction. The
program keeps a finite list of candidate rows, chosen before x. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows 
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Pullback
open SectorSchema

def chargeTest {L X I : Type} (p : ℕ) [Fact p.Prime] (b : Raw L X I)
    (read : ℕ → Shift.Source X I → Amount) (base : Formula) (d : ℕ) : Residue.Sweep p :=
  protocol base (fun k => b.samples p (Shift.compute b read k)) d

end ExactPrice.Pullback

open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
open Activation Activation.Extraction PriceDescent Window Panel
open ExactPrice.Residue
attribute [local implicit_reducible] Bose.map

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {p : ℕ} [Fact p.Prime] {ρ : 𝓞 ℚ →+* ZMod p}
    {Ω : Type*} {G : Filter Ω}

variable (D : Paired Z j ρ G)
variable {L α : Type} [Fintype L] [Fintype α]
    (V : View Plane L) (M : α → Mask) (x : α → L → 𝓞 ℚ) (t : ℝ)

open SectorSchema
abbrev MaskTable := Raw L (Empty ⊕ (Σ i, (M i).Y)) (V.maskBose M x).I
variable {b : MaskTable V M x} (fit : Raw.Fits (V.maskBose M x) t b)

include fit in
lemma Paired.charge_sectors {w : ℚ ≃+* K} {A : Unified.Row K → ℝ}
    (read : ℕ → Shift.Source (Empty ⊕ (Σ i, (M i).Y)) (V.maskBose M x).I →
      ExactPrice.Amount)
    (hd : ∀ k i, |(read k i).val - Shift.values (V.maskBose M x) t
      (∑ i, (M i).dummy t) i| ≤ (Grid.rounding k).val)
    {c : ℝ} (base : ExactPrice.Pullback.Formula)
    (quoted : ExactPrice.Pullback.Quotes w base (fun x => A x + -c))
    (h : Costs G (fun (_ : Unit) z => A (D.old z)) (D.sheet.net ρ V M x t) c) :
    ∀ d, (ExactPrice.Pullback.chargeTest p b read base d).Ready := by
  intro d
  let model := V.maskBose M x
  let c₀ := ∑ i, (M i).dummy t
  let δ := Shift.compute b read
  have he := Shift.correct model t c₀ b read hd
  let T := Ice.listFor ρ V M x t
  let := b.rows.eq
  let := b.taps.eq
  let k := ExactPrice.Pullback.precision d
  let r := Grid.rounding k
  change (⟨base k,r,b.samples p (δ k)⟩ : Sweep p).Ready
  rw [show b.samples p (δ k) = _ from funext (fit.same_list ρ (δ k))]
  exact D.ready w (levels T b.rows.all b.taps.all b.rows.cover b.taps.cover)
    (visits T _ _ _ _) A _ (fit.record ρ (δ k)) _ _ (Grid.rounding_spec k).1 h
    (Eventually.of_forall (quoted k)) (fun i => fit.reading D (δ k) i c₀ _ (he k i.val))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
