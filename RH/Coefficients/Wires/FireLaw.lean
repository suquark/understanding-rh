module
public import RH.Coefficients.Weights.FireLower
public import RH.Coefficients.Payments.SectorWeightRules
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

namespace Paper
open BoseInsertion
variable (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (hj₀ : ∀ x, v₀ (j₀ x) ≤ 1) {t : ℝ} (ht : 0 < t)
include hnv hj₀ ht

theorem weight_upper [Finite L] [Finite X] (T : Bose R L X) (w : BoseWeight K L X)
    (M : Mask) {z : Signal R L X} {g : PL} (hz : T.Read z g) (h0 : M.profile 0 < g 0) :
    (T.mask M z).fire P j₀ t (BoseWeight.rename Sum.inl w) ≤
      T.fire P j₀ t w + value G (M.dummy t) + value G (quote t (M.profile - g)⁺) := by
  let S : Cook R K G v₀ := ⟨P,j₀,hnv,hj₀,t,ht⟩
  exact S.upper M T w hz h0

theorem weight_lower (L : Type) [Finite L] :
    Comparison.WeightLower (P.readout j₀ t hnv (L:=L)) t := by
  intro X _ T w A z
  let S : Cook R K G v₀ := ⟨P,j₀,hnv,hj₀,t,ht⟩
  exact S.stationary_lower A T w z

theorem weight_free (L : Type) [Finite L] :
    Comparison.WeightFree (P.readout j₀ t hnv (L:=L)) t := by
  intro X _ T w A z g hr h0 hle
  have e := weight_upper P j₀ hnv hj₀ ht T w A hr h0
  rw [posPart_eq_zero.mpr (sub_nonpos.mpr hle),Flat.quote_zero ht,
    value_zero,add_zero] at e
  exact e

theorem finite_lower (L : Type) [Finite L] : Lower (P.readout j₀ t hnv (L:=L)).plain t :=
  Comparison.WeightLower.plain _ (weight_lower P j₀ hnv hj₀ ht L)

theorem finite_free (L : Type) [Finite L] : Free (P.readout j₀ t hnv (L:=L)).plain t :=
  Comparison.WeightFree.plain _ (weight_free P j₀ hnv hj₀ ht L)

end Paper
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
