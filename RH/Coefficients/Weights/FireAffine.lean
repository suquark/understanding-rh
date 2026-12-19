module
public import RH.Coefficients.Wires.FireProduct
public import RH.Coefficients.Wires.FireFace
public import RH.Coefficients.Bose.API
public import RH.Coefficients.Bose.Products
public import RH.Coefficients.Bose.Face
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

attribute [local implicit_reducible] addRows addTaps model
variable {I : Type} [Fintype Y] [Finite I] (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (t : ℝ)
section
include hnv
variable [Finite L] [Finite X] (T : Bose R L X)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

lemma fire_add_model (w : BoseWeight K L X) :
    ((T.addRows r).addTaps a (fun i => Signal.lin (A i) (fun y => Signal.var (.inr y)))).fire P j₀ t (BoseWeight.rename Sum.inl w) =
      T.fire P j₀ t w + (model r a A).fire P j₀ t 1 := by
  rw [← prod_model, ← comap_weight_one, fire_comap P j₀ hnv, fire_prod P j₀ hnv]

lemma fire_affine_lower (z : I → Signal R L X) (w : BoseWeight K L X) :
    T.fire P j₀ t w + (model r a A).fire P j₀ t 1 ≤
      ((T.addRows r).addTaps a (fun i =>
        Signal.lin (A i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (z i))).fire P j₀ t (BoseWeight.rename Sum.inl w) := by
  rw [← fire_add_model P j₀ hnv]
  let p (i : I) : Signal R L (X ⊕ Y) := Signal.lin (A i) (fun y => Signal.var (.inr y))
  let u : X ⊕ Y → ℝ := Sum.elim (fun _ => 0) (fun _ => -1)
  have h (x) : u (.inl x) = 0 := rfl
  refine fire_face P j₀ t ((T.addRows r).addTaps a (fun i => p i + Signal.rename Sum.inl (z i)))
    u (Sum.elim (fun _ => 0) (fun _ => -1)) (((T.addRows r).addTaps a p).tap) ?_ _ _ ?_
  case refine_2 => exact fun l => .rename_zero h (w l)
  rintro l (j | i)
  · simpa using! plain_face_rename j₀ l h (T.tap j)
  · change IsFace u (-1) (plainSeries j₀ l (p i + Signal.rename Sum.inl (z i))) (plainSeries j₀ l (p i))
    have hp : IsFace u (-1) (plainSeries j₀ l (p i)) (plainSeries j₀ l (p i)) :=
      plain_face_lin j₀ l (A i) (f := Sum.inr) (fun _ => rfl)
    rw [map_add]
    simpa using hp.add ((plain_face_rename j₀ l h (z i)).zero_lower (by norm_num))

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
