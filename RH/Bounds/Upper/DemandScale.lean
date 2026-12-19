module
public import RH.Bounds.Upper.DemandEntries

/-! Dyadic scales and powers of integer representatives. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Visit

def a (m : ℕ) := ((2:ℝ)^m)⁻¹
lemma pos (m : ℕ) : 0 < a m := by unfold a; positivity
def sumDist (s : Finset Plane) := ∑ x ∈ s, dist x (0:Plane)

variable {K : Subfield ℂ} [NumberField K] {X : Type} [Finite X]

omit [NumberField K] [Finite X] in
lemma map_power {F : Type} [CommRing F] (φ : 𝓞 ℚ →+* F) (T : X → 𝓞 ℚ) (k : ℕ) :
    φ ∘ tpow T k = tpow (φ ∘ T) k := by
  funext a
  simp [tpow]

omit [NumberField K] [Finite X] in
lemma powers {F : Type} [Field F] {f : X → F} (nz : f ≠ 0) (k : ℕ) : tpow f k ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
  refine Function.ne_iff.mpr ⟨fun _ => x,?_⟩
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hx)

end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
