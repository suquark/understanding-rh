-- Modified for the binary construction. See NOTICE.
module
public import RH.Coefficients.Wires.FireBase

/-! The fixed Euclidean length specialization used in the one-row calculation. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Real
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ}
    (P : Family G v₀ (id : Plane → Plane))

theorem fixedWire (hcal : P.Calibrated) : P.WireLengths (fun _ v => ‖v‖) := by
  unfold Calibrated at hcal
  simpa only [hcal,dist_zero_left] using P.variableWire

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {L X I : Type} [Finite L] [Finite X] [Finite I]
  (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane))

variable (hnv : IsNonarchimedean v₀)
open Panel
variable (a : Graded K L X I) (x : X) (i : I)
    [Subsingleton X] [Subsingleton I] [Subsingleton L] [Nonempty L]
    (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)
include hnv hcoeff
theorem heat_value (hcal : P.Calibrated) {b : ℝ} (hb : b < 0)
    (hscore : ∀ d : Deg X I, d.1 x = d.2 i → a.score d = b * d.1 x) :
    P.graded a = value G
      (‖a.tap i - a.row x‖ * Real.log (1 / (1 - Real.exp (b / ‖a.tap i - a.row x‖)))) := by
  exact heat_value_rows P hnv _ (P.fixedWire hcal) a x i hcoeff hb hscore

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R L X Y : Type} [CommRing R]

attribute [local implicit_reducible] empty model
variable (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) {t : ℝ}

include hnv in
theorem fire_model_wire (hcal : P.Calibrated) (ht : 0 < t) (r a : Pair) (h : a.b < r.b) :
    (model (fun _ : Unit => r) (fun _ : Unit => a) (fun _ _ => (1 : R))).fire P j₀ t =
      value G (‖a.site - r.site‖ *
        Real.log (1 / (1 - Real.exp ((a.b - r.b) / t / ‖a.site - r.site‖)))) := by
  exact fire_model_wire_rows P j₀ hnv _ (P.fixedWire hcal) ht r a h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
