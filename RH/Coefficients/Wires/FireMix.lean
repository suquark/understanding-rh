-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Geometry.Sharing.Lanes.PaperMix
public import RH.Coefficients.Wires.FireMid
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
attribute [local implicit_reducible] place addTap addTaps
variable [Finite L] [Finite X] (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (t : ℝ)
    (T : Bose R L X)
include hnv

theorem fire_mid (r₁ r₂ : X → Pair) (a₁ a₂ : T.I → Pair) :
    let A := (T.place r₁ a₁).fire P j₀ t
    let B := (T.place r₂ a₂).fire P j₀ t
    let C := (T.place ((1/2:ℝ) • r₁ + (1/2:ℝ) • r₂)
      ((1/2:ℝ) • a₁ + (1/2:ℝ) • a₂)).fire P j₀ t
    C + C ≤ A + B := by
  dsimp only
  simp only [← grid_fire, PriceDescent.Window.Family.graded]
  exact Panel.mix_half (fire_mix P j₀ hnv t T r₁ r₂ a₁ a₂ (by norm_num) (by norm_num) (by norm_num))

theorem fire_combo (z : Signal R L X) (a b : Pair)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    {c : Panel G}
    (ha : (T.addTap a z).fire P j₀ t ≤ c) (hb : (T.addTap b z).fire P j₀ t ≤ c) :
    (T.addTap (u • a + v • b) z).fire P j₀ t ≤ c := by
  have h := fire_mix P j₀ hnv t (T.addTap a z) T.row T.row
    (T.addTap a z).loc (T.addTap b z).loc hu hv hs
  have e : u • (T.addTap a z).loc + v • (show (T.addTap a z).I → Pair from (T.addTap b z).loc) =
      (T.addTap (u • a + v • b) z).loc := by
    funext i
    rcases i with i | i
    · change u • T.loc i + v • T.loc i = T.loc i
      rw [← add_smul, hs, one_smul]
    · rfl
  rw [e, ← add_smul, hs, one_smul] at h
  rw [←grid_fire] at ha hb ⊢
  exact Panel.mix_le hu hv hs h ha hb

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
