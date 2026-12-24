module
public import RH.Coefficients.Score.QSupply
public import RH.Coefficients.Score.RawRows

/-! Give the two added taps zero shift. The same two families of
signals then serve at either choice of the shift parameter. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
open OAI.NumberTheory.Transcendence Tensor
open Filter PriceDescent.Window
attribute [local implicit_reducible] supply Bose.addTaps tilt
variable {R K L X Y I : Type} [CommRing R] [Field K] [Fintype Y]
    (T : Bose R L X) (u w : Y → Pair) (x y : Y → Signal R L X)

def charge (γ : I → ℝ) : ((I ⊕ Y) ⊕ Y) → ℝ := Sum.elim (Sum.elim γ 0) 0

lemma supply_valid {ρ : X → ℝ} {γ : T.I → ℝ} {p : ℕ} {D : LocalData R K p}
    {P : AbsoluteValue K ℝ} {t : ℝ}
    (h : ∀ i, payable D P t ρ (γ i) (T.tap i))
    (hx : ∀ i, payable D P t ρ 0 (x i)) (hy : ∀ i, payable D P t ρ 0 (y i)) :
    ∀ i, payable D P t ρ (charge γ i) ((supply T u w x y).tap i) := by
  rintro ((i | i) | i)
  · exact h i
  · exact hx i
  · exact hy i

lemma tilt_supply (ρ : X → ℝ) (γ : T.I → ℝ) (d : ℝ) :
    tilt (supply T u w x y) ρ (charge γ) d = supply (tilt T ρ γ d) u w x y := by
  refine Bose.ext rfl rfl rfl ?_ HEq.rfl
  apply heq_of_eq
  funext i
  rcases i with (i | i) | i
  · rfl
  · change shift (d*0) (u i) = u i
    rw [mul_zero,shift_zero]
  · change shift (d*0) (w i) = w i
    rw [mul_zero,shift_zero]

section
variable [Finite L] [Finite X] {Ω : Type*} {G : Filter Ω} {v : AbsoluteValue K ℝ}

lemma supply_tilt_eq (F : Family G v (id : Plane → Plane)) (hv : IsNonarchimedean v)
    (φ : R →+* K) (hint : ∀ x, v (φ x) ≤ 1) {t : ℝ} (ht : 0 < t)
    (a r : Y → Pair) (z : Y → Signal R L X) {p : ℕ} (hp : 0 < p)
    (ρ : X → ℝ) (γ : T.I → ℝ) (d : ℝ)
    (hx : ∀ i, (tilt T ρ γ d).Taps (x i) (u i))
    (hy : ∀ i, (tilt T ρ γ d).Taps (y i) (w i))
    (ha : ∀ i, (a i).site = (u i).site ∧ p * (a i).b ≤ (u i).b)
    (hr : ∀ i, (r i).site = (w i).site ∧ p * (r i).b ≤ (w i).b) :
    F.graded (grid φ t (tilt (supply T u w x y) ρ (charge γ) d) a r z p (fun i => (x i,y i))) =
      F.bose φ t (system (tilt T ρ γ d) a r z) := by
  rw [tilt_supply]
  exact supply_eq F hv φ hint ht _ a r z hp u w x y hx hy ha hr

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
end
