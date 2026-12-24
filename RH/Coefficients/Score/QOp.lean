module
public import RH.Coefficients.Score.QEntry

/-! Supply one missing summand using a tap available on the indicated
end. The inverse shift has integer coefficients with the same support,
so applying the inequality in both directions gives equality. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
open OAI.NumberTheory.Transcendence Tensor
open Filter Graded Panel PriceDescent.Window
open scoped Classical
attribute [local implicit_reducible] system Bose.addTaps Bose.addRows
variable {R K L X Y : Type} [CommRing R] [Field K] [Finite L] [Finite X] [Fintype Y]
    {Ω : Type*} {G : Filter Ω} {v : AbsoluteValue K ℝ}
    (F : Family G v (id : Plane → Plane)) (hv : IsNonarchimedean v)
    (φ : R →+* K) (hint : ∀ x, v (φ x) ≤ 1) {t : ℝ} (ht : 0 < t)
    (T : Bose R L X) (a r : Y → Pair) (z : Y → Signal R L X)
    {p : ℕ} (hp : 0 < p) {b c : Y → Signal R L X × Signal R L X}

def available (T : Bose R L X) (p : ℕ) (u : Pair) (j : T.I) : Prop :=
  u.site = (T.loc j).site ∧ p * u.b ≤ (T.loc j).b

omit [Finite L] [Finite X] in
private lemma tap_score (u : T.I) (k : ℕ) :
    T.score t (0,Finsupp.single u k) = (k:ℝ) * (T.loc u).b / t := by
  simp [Bose.score]

omit [Finite L] [Finite X] in
private lemma both_score (x : X) (u : T.I) (n k : ℕ) :
    T.score t (Finsupp.single x n,Finsupp.single u k) =
    ((k:ℝ) * (T.loc u).b - (n:ℝ) * (T.row x).b) / t := by
  simp [Bose.score]

include hv hint ht hp in
lemma step_le (i : Y) (j : T.I) (atEnd : available T p (a i) j ∨ available T p (r i) j)
    (u : ℕ → ℤ)
    (here : ∀ w : L, PowerProjection.move p
      ((b i).1 w,(b i).2 w) ((c i).1 w,(c i).2 w) (T.tap j w) u (z i w))
    (others : ∀ k, k ≠ i → c k = b k) :
    F.graded (grid φ t T a r z p c) ≤ F.graded (grid φ t T a r z p b) := by
  let A := grid φ t T a r z p b
  let f := (grid φ t T a r z p c).coeff
  change F.graded (replace A f) ≤ F.graded A
  have ne : (Sum.inr i : T.I ⊕ Y) ≠ .inl j := by simp
  rcases atEnd with h | h
  · refine lower F hv φ hint A f hp _ _ ne (fun n q => (PowerProjection.coeff p u n q:R)) h.1 ?_ ?_
    · intro l d
      change φ (entry T z p c l d) = _
      rw [power_entry T z i j l d hp u here others,map_sum]
      exact Finset.sum_congr rfl fun _ _ => map_mul φ _ _
    · intro q
      change (system T a r z).score t (0,Finsupp.single (Sum.inr i) (p*q)) ≤
        (system T a r z).score t (0,Finsupp.single (Sum.inl j) q)
      rw [tap_score,tap_score,Nat.cast_mul]
      apply div_le_div_of_nonneg_right _ ht.le
      rw [mul_comm (p:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg q)
  · refine raiseRow F hv φ hint A f hp _ _ ne (fun k q =>
      (PowerProjection.rowcoeff p u k q:R)) (.inr i) h.1 ?_ ?_ ?_
    · intro l d nz
      exact entry_support T z i l d (fun no => nz (by change φ (entry T z p b l d) = _; rw [no,map_zero]))
    · intro l d
      change φ (entry T z p c l d) = _
      rw [row_entry T z i j l d hp u here others,map_sum]
      exact Finset.sum_congr rfl fun _ _ => map_mul φ _ _
    · intro q
      change 0 ≤ (system T a r z).score t
        (Finsupp.single (Sum.inr i) (p*q),Finsupp.single (Sum.inl j) q)
      rw [both_score,Nat.cast_mul]
      apply div_nonneg _ ht.le
      rw [sub_nonneg,mul_comm (p:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg q)

include hv hint ht hp in
lemma step_eq (i : Y) (j : T.I) (atEnd : available T p (a i) j ∨ available T p (r i) j)
    (here : ∀ w : L, let f := ((b i).1 w,(b i).2 w)
                     let g := ((c i).1 w,(c i).2 w)
                     let x := T.tap j w
                     PowerProjection.move p f g x (PowerProjection.signed p) (z i w) ∧
                     PowerProjection.move p g f x (PowerProjection.undo p) (z i w))
    (others : ∀ k, k ≠ i → c k = b k) :
    F.graded (grid φ t T a r z p c) = F.graded (grid φ t T a r z p b) := by
  exact le_antisymm
    (step_le F hv φ hint ht T a r z hp i j atEnd _ (fun w => (here w).1) others)
    (step_le F hv φ hint ht T a r z hp i j atEnd _ (fun w => (here w).2)
      (fun k ne => (others k ne).symm))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
end
