module
public import RH.Coefficients.Local.KCell
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Bose.Paper Panel PriceDescent.Window
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (F : Family G v (id : Plane → Plane)) (hv : IsNonarchimedean v)
    {R L X : Type} [CommRing R] [Finite L] [Finite X]

namespace Bose
variable {Y : Type} [Finite Y] (j : R →+* K) (hi : ∀ x, v (j x) ≤ 1)
    {t : ℝ} (ht : 0 < t) {T : Bose R L X} {U : Bose R L Y}
include hv hi ht in
lemma fire_yoneda {w : BoseWeight K L X} {v : BoseWeight K L Y}
    (e : X ≃ Y) (hw : BoseWeight.rename e w = v)
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : Y → Z), Function.Injective f →
      (T.Embeds V (f ∘ e) ↔ U.Embeds V f)) :
    T.fire F j t w = U.fire F j t v := by
  subst v
  apply le_antisymm
  · exact fire_mono F j hv hi ht ((h U id Function.injective_id).mpr (.refl _)) w
  · have back : U.Embeds T e.symm := (h T e.symm e.symm.injective).mp (by
      simpa using Embeds.refl T)
    simpa [BoseWeight.rename_rename] using fire_mono F j hv hi ht back (BoseWeight.rename e w)

end Bose

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
