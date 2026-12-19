module
public import RH.Bounds.Lower.DemandFair
public import RH.Bounds.Assembly.DemandPressure
public import RH.Bounds.PrimePowers.Balance.SectorPull
public import RH.Coefficients.Bose.Coeff
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows 
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
open Activation Activation.Extraction PriceDescent Window Panel
attribute [local implicit_reducible] Bose.map

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {p : ℕ} [Fact p.Prime] {ρ : 𝓞 ℚ →+* ZMod p}
    {Ω : Type*} {G : Filter Ω}

structure Paired (Z : Kit K) (j : 𝓞 ℚ →+* K) (ρ : 𝓞 ℚ →+* ZMod p) (G : Filter Ω) where
  old : Ω → Unified.Row K
  recover : Filter.map old G = plus Z
  sheet : Ice G (ZMod p)
  under {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 ℚ)
    (nz : ρ ∘ T ≠ 0) {δ : ℝ} : 0 < δ → ∀ᶠ u in G,
      sheet.val u (Live.of L (ρ ∘ T) nz) ≤ (old u).H (ticket L (j ∘ T)) + δ

def paired (Z : Kit K) (j : 𝓞 ℚ →+* K) (ρ : 𝓞 ℚ →+* ZMod p)
    {d : Unified.Task K} (w : ℚ ≃+* K) (v : ↥d.primes) (hp : v.val.resPrime.val = p) :
    Paired Z j ρ (Visit.Sheet.mk Z w j ρ d v hp).lock where
  old z := z.1.2.2
  recover := (Visit.Sheet.mk Z w j ρ d v hp).recover
  sheet := (Visit.Sheet.mk Z w j ρ d v hp).residue
  under _ _ nz _ hd := (Visit.Sheet.mk Z w j ρ d v hp).under_residue nz hd

variable {L α : Type} [Fintype L] [Fintype α]
    (V : View Plane L) (M : α → Mask) (x : α → L → 𝓞 ℚ) (t : ℝ)

lemma lifted {k : Type} [Field k] (φ : 𝓞 ℚ →+* k) {n : ℕ}
    (d : Graded.Deg (Empty ⊕ (Σ i, (M i).Y)) (V.maskBose M x).I) :
    let A := Ice.listFor φ V M x t
    let T := (V.maskBose M x).graded t 1
    let Y := T.sectorView n d
    (A.sectorView n d).expand (A.sector n d) = φ ∘ Y.expand (T.sector n d) := by
  intro A T Y
  have he : A.sector n d = φ ∘ T.sector n d := by
    have hc : ∀ l i, A.coeff l i = φ (T.coeff l i) := by
      intro l i
      simpa only [map_one] using (V.maskBose M x).graded_map_coeff t φ 1 l i
    funext z
    exact Graded.sector_map T A φ hc z
  rw [he]
  exact Y.expand_hom φ _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
