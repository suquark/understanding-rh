module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Wires.FireLaw
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R L X Y : Type} [CommRing R]

open BoseInsertion BoseMeasure
variable (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (hcal : P.Calibrated) (hj₀ : ∀ x, v₀ (j₀ x) ≤ 1) {t : ℝ} (ht : 0 < t)
include hnv hcal hj₀ ht

theorem fire_tap [Finite L] [Finite X] (T : Bose R L X)
    (a : Pair) {z : Signal R L X} {g : PL} (hr : T.Read z g) (h0 : a.b < g 0) :
    (T.addTap a z).fire P j₀ t ≤ T.fire P j₀ t + value G (quote t (a.pl - g)⁺) := by
  let S : Cook R K G v₀ := ⟨P,j₀,hnv,hj₀,t,ht⟩
  have e := S.taps hcal T (fun _ : Unit => a) hr (by simpa [BoseInsertion.env_const] using h0)
  rw [BoseInsertion.env_const] at e
  exact e

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
