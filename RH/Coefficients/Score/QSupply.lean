module
public import RH.Coefficients.Score.QFinish
import RH.Coefficients.Wires.FireExtra

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
open OAI.NumberTheory.Transcendence Tensor
open Filter Graded Panel PriceDescent.Window
open scoped Classical
variable {R K L X Y : Type} [CommRing R] [Field K] [Finite L] [Finite X] [Fintype Y]
    {Ω : Type*} {G : Filter Ω} {v : AbsoluteValue K ℝ}
    (F : Family G v (id : Plane → Plane)) (hv : IsNonarchimedean v)
    (φ : R →+* K) (hint : ∀ x, v (φ x) ≤ 1) {t : ℝ} (ht : 0 < t)
    (T : Bose R L X) (a r : Y → Pair) (z : Y → Signal R L X)
    {p : ℕ} (hp : 0 < p)

attribute [local implicit_reducible] system Bose.addRows Bose.addTaps
variable (u w : Y → Pair) (x y : Y → Signal R L X)

/-- Two requested signals can be made actual taps before adding the
private rows. Only the corrected array needs to keep these extra taps. -/
def supply (T : Bose R L X) (u w : Y → Pair) (x y : Y → Signal R L X) : Bose R L X :=
  (T.addTaps u x).addTaps w y

attribute [local implicit_reducible] supply

omit [Finite X] [Finite L] in
lemma system_mono {U : Bose R L X} (h : T.Embeds U id) :
    (system T a r z).Embeds (system U a r z) id := by
  let s (i : Y) := Signal.rename Sum.inl (z i) - Signal.var (.inr i : X ⊕ Y)
  have ho : T.Embeds (system U a r z) (id ∘ Sum.inl) :=
    (h.trans (U.embeds_addRows r)).trans ((U.addRows r).embeds_addTaps a s)
  refine (ho.addRows (r := r) Function.injective_id (fun _ => rfl)).addTaps ?_
  intro i
  rw [Signal.rename_id]
  exact (U.addRows r).taps_addTaps a s i

include hv hint ht hp in
lemma supply_eq (hx : ∀ i, T.Taps (x i) (u i)) (hy : ∀ i, T.Taps (y i) (w i))
    (ha : ∀ i, (a i).site = (u i).site ∧ p * (a i).b ≤ (u i).b)
    (hr : ∀ i, (r i).site = (w i).site ∧ p * (r i).b ≤ (w i).b) :
    F.graded (grid φ t (supply T u w x y) a r z p (fun i => (x i,y i))) =
      F.bose φ t (system T a r z) := by
  let U := supply T u w x y
  have up : T.Embeds U id := (T.embeds_addTaps u x).trans ((T.addTaps u x).embeds_addTaps w y)
  have down : U.Embeds T id := by
    refine ((Bose.Embeds.refl T).addTaps (b := u) (z := x) ?_).addTaps ?_
    · intro i
      rw [Signal.rename_id]
      exact hx i
    · intro i
      rw [Signal.rename_id]
      exact hy i
  have eq := grid_eq F hv φ hint ht U a r z hp (fun i => Sum.inl (Sum.inr i))
    (fun i => Sum.inr i) ha hr
  refine eq.trans (le_antisymm ?_ ?_)
  · exact Bose.fire_mono F φ hv hint ht (system_mono U a r z down)
  · exact Bose.fire_mono F φ hv hint ht (system_mono T a r z up)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
end
