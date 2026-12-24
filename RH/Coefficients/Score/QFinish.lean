module
public import RH.Coefficients.Score.QOrigin
public import RH.Coefficients.Score.QOp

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

include hv hint ht hp

/-- Change one private factor at a time. Repeated requests for an old
tap are allowed. -/
private lemma grid_add (b c : Y → Signal R L X × Signal R L X) (j : Y → T.I)
    (h : ∀ i, available T p (a i) (j i) ∨ available T p (r i) (j i))
    (adv : ∀ i w, let f := ((b i).1 w,(b i).2 w)
                  let g := ((c i).1 w,(c i).2 w)
                  let x := T.tap (j i) w
                  PowerProjection.move p f g x (PowerProjection.signed p) (z i w) ∧
                  PowerProjection.move p g f x (PowerProjection.undo p) (z i w)) :
    F.graded (grid φ t T a r z p c) = F.graded (grid φ t T a r z p b) := by
  let part (s : Finset Y) (i : Y) := if i ∈ s then c i else b i
  have aux (s : Finset Y) : F.graded (grid φ t T a r z p (part s)) =
      F.graded (grid φ t T a r z p b) := by
    induction s using Finset.induction_on with
    | empty => simp [part]
    | @insert i s hi ih =>
      refine Eq.trans ?_ ih
      refine step_eq F hv φ hint ht T a r z hp i (j i) (h i) ?_ ?_
      · intro w
        simpa only [part,Finset.mem_insert_self,ite_true,ite_eq_right hi] using adv i w
      · intro k ne
        simp [part,ne]
  simpa [part] using aux Finset.univ

lemma grid_eq (j₀ j₁ : Y → T.I)
    (h₀ : ∀ i, available T p (a i) (j₀ i)) (h₁ : ∀ i, available T p (r i) (j₁ i)) :
    F.graded (grid φ t T a r z p (fun i => (T.tap (j₀ i),T.tap (j₁ i)))) =
      F.bose φ t (system T a r z) := by
  let data i := (T.tap (j₀ i),(0:Signal R L X))
  have left := grid_add F hv φ hint ht T a r z hp 0 data j₀ (fun i => .inl (h₀ i))
    (fun i w => PowerProjection.power_both hp (z i w) (T.tap (j₀ i) w))
  have right := grid_add F hv φ hint ht T a r z hp data
    (fun i => (T.tap (j₀ i),T.tap (j₁ i))) j₁ (fun i => .inr (h₁ i))
    (fun i w => PowerProjection.row_both hp (z i w) (T.tap (j₀ i) w) (T.tap (j₁ i) w))
  rw [right,left,grid_zero _ _ _ _ _ _ hp]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
end
