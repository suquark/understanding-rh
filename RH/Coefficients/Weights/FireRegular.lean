module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Sharing.Lanes.PaperBounded
public import RH.Coefficients.Weights.FireModel
public import RH.Coefficients.Masks.ProofRegular
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
open Bose Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ}
  {R L X Y I J : Type} [CommRing R]

namespace Cook
variable (S : Cook R K G v₀)

variable [Fintype Y] [Finite I] [Finite J]
/-- The scalar model is evaluated in a panel. Its reading may depend on
the price row. The recurrence uses one fixed displacement at a time. -/
structure WireRule (S : Cook R K G v₀) where
  quote : Pair → Panel G
  wire (c d : Pair) : d.b < 0 →
    S.scalar c (fun _ : Unit => c + d) = quote d
  double (d : Pair) : d.b < 0 → quote (d+d) = quote d + quote d
  bound (c a : Pair) : a.b < c.b → Bounded (S.scalar c (fun _ : Unit => a))

/-- A joint list of linear taps costs no more than the separate lists. -/
lemma cost_join (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
    (b : J → Pair) (B : J → Y → R) :
    S.cost r (Sum.elim a b) (Sum.elim A B) ≤ S.cost r a A + S.cost r b B := by
  have h := S.increment r Empty.elim Empty.elim b B (model r a A) Signal.var
    (model_row r a A) isEmptyElim
  rw [S.cost_empty, add_zero, model_addTaps] at h
  refine h.trans (add_le_add_right (S.cost_mono_reindex ?_) _)
  rintro (e|j)
  · exact e.elim
  · exact ⟨j, rfl, rfl⟩

variable (charge : ∀ c a : Pair, a.b < c.b → Bounded (S.scalar c (fun _ : Unit => a)))
include charge

lemma scalar_finite_by (c : Pair) (a : I → Pair) (ha : ∀ i, Below (a i) c) :
    Bounded (S.scalar c a) := by
  induction h : Nat.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl _ =>
      rw [S.scalar_base _ _ isEmptyElim]
      exact Bounded.zero
    | inr hI =>
      obtain ⟨i⟩ := hI
      have hi : Bounded (S.scalar c (fun _ : Unit => a i)) := by
        rcases ha i with he | hlt
        · rw [S.scalar_base _ _ (fun _ => he)]
          exact Bounded.zero
        · exact charge c (a i) hlt
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun h => h rfl
      have hrest := ih _ hlt (fun j : {j // j ≠ i} => a j) (fun j => ha j) rfl
      unfold scalar at hi hrest ⊢
      apply (hi.add hrest).lower (S.cost_nonneg _ _ _)
      refine le_trans (S.cost_mono_reindex ?_) (S.cost_join _ _ _ _ _)
      intro j
      by_cases he : j = i
      · subst j
        exact ⟨.inl (), rfl, rfl⟩
      · exact ⟨.inr ⟨j, he⟩, rfl, rfl⟩

lemma cost_finite_by {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (ha : Regular r a A) : Bounded (S.cost r a A) := by
  let d (y) (i : {i // A i y ≠ 0}) := a i
  have hsum : Bounded (∑ y, S.scalar (r y) (d y)) :=
    Finset.sum_induction _ Bounded (fun _ _ hx hy => hx.add hy)
      Bounded.zero (fun y _ => S.scalar_finite_by charge _ _ (fun i => ha _ _ i.prop))
  rw [← S.diagonal] at hsum
  apply hsum.lower (S.cost_nonneg _ _ _)
  refine S.cost_mono fun i => Taps.sum fun y _ => ?_
  by_cases h : A i y = 0
  · rw [h, zero_smul]
    exact Taps.zero _
  · apply Taps.smul
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨⟨y, i, h⟩, rfl, rfl⟩

end Cook
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
