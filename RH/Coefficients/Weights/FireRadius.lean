module
public import RH.Coefficients.Wires.FireLaw
import RH.Geometry.Integration.Quote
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
variable (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (hj₀ : ∀ x, v₀ (j₀ x) ≤ 1) {t : ℝ} (ht : 0 < t)
include hnv hj₀ ht

theorem fire_tap [Finite L] [Finite X] (T : Bose R L X) (w : BoseWeight K L X)
    (a : Pair) {z : Signal R L X} {g : PL} (hr : T.Read z g) (h0 : a.b < g 0) :
    (T.addTap a z).fire P j₀ t w ≤ T.fire P j₀ t w + value G (quote t (a.pl - g)⁺) := by
  let S : Cook R K G v₀ := ⟨P,j₀,hnv,hj₀,t,ht⟩
  have e := S.taps T w (fun _ : Unit => a) hr (by simpa [BoseInsertion.env_const] using h0)
  rw [BoseInsertion.env_const] at e
  exact e

theorem fire_tap_radius [Finite L] [Finite X] {T : Bose R L X}
    {a : Pair} {z : Signal R L X} {g : PL} {r h : ℝ}
    (hr : T.Read z g) (hr0 : 0 < r)
    (hball : ∀ x : Plane, ‖x‖ ≤ r → a.pl x < g x)
    (hh : 0 < h) (w : BoseWeight K L X) :
    (T.addTap a z).fire P j₀ t w ≤
      (T.addTap ⟨a.site, a.b - h⟩ z).fire P j₀ t w + value G (h * (16 / r)) := by
  let S : Cook R K G v₀ := ⟨P,j₀,hnv,hj₀,t,ht⟩
  let b : Pair := ⟨a.site, a.b - h⟩
  let U := T.addTap b z
  have emb : T.Embeds U id := embeds_addTaps ..
  have hu : U.Read z (g ⊔ b.pl) :=
    (show U.Read z g by simpa using emb.read hr).sup (.tap (taps_addTaps _ _ _ ()))
  have emb' : (T.addTap a z).Embeds (U.addTap a z) id := by
    unfold addTap
    refine (emb.trans (embeds_addTaps ..)).addTaps ?_
    intro i
    simp only [Function.comp_id, Signal.rename_id]
    exact taps_addTaps _ _ _ ()
  have ha : a.b < g 0 := by simpa using hball 0 (by simpa using hr0.le)
  have hi : a.b < (g ⊔ b.pl) 0 := ha.trans_le (le_max_left ..)
  refine (S.same emb' w).trans ((fire_tap P j₀ hnv hj₀ ht U w a hu hi).trans ?_)
  have flat : Flat (a.pl - (g ⊔ b.pl))⁺ := Flat.excess (by simpa using hi)
  refine add_le_add_right (value_le (ArcCost.radial_cap ht flat hr0 hh ?_ ?_)) _
  · intro X hsmall
    exact posPart_nonpos.mpr (sub_nonpos.mpr ((hball X hsmall).le.trans (le_sup_left ..)))
  · intro X
    refine max_le (sub_le_comm.mp ?_) hh.le
    refine le_sup_of_le_right ?_
    simp [b, Pair.apply_def, add_sub_assoc]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
