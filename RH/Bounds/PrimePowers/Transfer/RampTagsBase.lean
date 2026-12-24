module
public import RH.Prices.Places.Sensors.SectorThermal

/-! One explicit two-clause mask per positive prime share.
Its profile lies below both available bounds. Only a maximizing
mask is needed to compare the two output systems. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain Primes NumberField
open Certified.RationalRead.LocalBound.FiniteDemand

namespace RampTags

def Covered {ι : Type} (p : Nat.Primes) (c : ℝ) (plus minus : Tent)
    (B : ι → TagRequest) : Prop :=
  ∃ (used : ι → Prop) (H : ι → Tent) (e : ℝ), 0 < e ∧
    (∀ i, used i → ∀ x, (H i).W x ≤ minus.W x + c * ((B i).order * dLog p)) ∧
    (∀ i, used i → ∀ f, (B i).condition f → ∀ q : Plane,
      (H i).W (q 0) + e ≤ max (max 0 (minus.W (q 0))) (f q)) ∧
    (∀ x, max 0 (minus.W x) < plus.W x → ∃ i, used i ∧ plus.W x ≤ (H i).W x)

def Requests {L : Type} (V : View Plane L) (S : Sensors (𝓞 ℚ) L)
    (v : FinPlace ℚ) {ι : Type} {κ : ι → Type}
    (z : ι → L → 𝓞 ℚ) (B : ∀ j, κ j → TagRequest) (a : ℚ) : Prop :=
  Tagged V S v (fun jk : Σ j, κ j => z jk.1) (fun jk => B jk.1 jk.2) a

end RampTags
end
