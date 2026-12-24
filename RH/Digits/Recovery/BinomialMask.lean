module
public import RH.Digits.Recovery.BinomialBits
public import RH.Bounds.PrimePowers.Readout.Read
public import RH.Bounds.PrimePowers.Readout.Change
public import RH.Coefficients.Bose.TapPL

/-! Work on the original mask indices on both sides of reduction. -/
@[expose] public noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
namespace UniformDigits.BinomialRead

variable {X L : Type}

def letters (R : Type) [CommRing R] (z : X → L → ℤ) (j : X → ℕ) (i : X) (l : L) : R :=
  digit (z i l) (j i)

variable {R : Type} [CommRing R] [Finite X]
    (V : View Plane L) (M : X → Mask) (z : X → L → ℤ) (j : X → ℕ)

lemma mask_map {S : Type} [CommRing S] (ρ : R →+* S) :
    (V.maskBose M (letters R z j)).map ρ = V.maskBose M (letters S z j) := by
  rw [View.map_maskBose]
  have eq : (fun i => ρ ∘ letters R z j i) = letters S z j := by
    funext i l
    exact map_intCast ρ _
  rw [eq]

end UniformDigits.BinomialRead
