module
public import RH.Bounds.Reading.CoverSector
public import RH.Bounds.Assembly.DemandPressure
public import RH.Bounds.Demand.DemandCombine

/-! Single finite comparison sufficient for each exact output. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
open Activation Activation.Extraction
attribute [local implicit_reducible] Bose.map

open Real

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (w : ℚ ≃+* K)
    (j : 𝓞 ℚ →+* K) {p : ℕ} [Fact p.Prime]
    (ρ : 𝓞 ℚ →+* ZMod p) {t : ℝ}
    {L : Type} [Fintype L] [Nonempty L]

def rise (V : View Plane L) (g : ℝ) :=
  fun (_:Unit) (u : Unified.Row K) => u.H (Unified.Observation.centerRaw K V).obj + g

def auxiliaryRows (r : Lane (𝓞 ℚ) L) (t : ℝ) :=
  rate j (⊥ : View Plane r.b.Z) r.catalyst (fun _ z => (z:𝓞 ℚ)) t

def chargeRows (V : View Plane L) (S : Sensors (𝓞 ℚ) L) (t : ℝ) :=
  rate j V S.masks S.z t

def amplified (r : Lane (𝓞 ℚ) L) (V : View Plane L) (t : ℝ) : Prop :=
  Costs (plus Z)
    (fun b : (data j (V ⊔ View.copy r.s r.w) r.S.masks r.S.z t).LiveTest ×
      (data j (⊥ : View Plane r.b.Z) r.catalyst (fun _ z => (z:𝓞 ℚ)) t).LiveTest =>
      fun u => chargeRows j (V ⊔ View.copy r.s r.w) r.S t b.1 u +
        auxiliaryRows j r t b.2 u)
    (chargeRows j V r.S t)
    (indexWidth r.d r.s * log r.b.C.card / r.b.B + ‖r.s‖ * log r.b.Z'.card)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
