module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Bridge
public import RH.Coefficients.Bose.Split

/-!
# Local operations on taps

We bound the pressure with certain taps (held classical values, row variables,
products and sums) in terms of the pressure with just the taps needed
to produce them. We use the coefficient-level branching rule. In every
case except addition we can make deterministic requests. Addition branches
by binomial expansion.
-/

public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor Graded

-- To reduce tap-index type projections
attribute [local implicit_reducible] addTap addTaps

variable {R K L X : Type} [CommRing R] [Field K]
  (T : Bose R L X) (t : ℝ) (w : BoseWeight K L X)

/-! ## Single-tap formulas -/

section
variable (a : Pair) (z : Signal R L X)

lemma score_split (d : Deg X (T.I ⊕ Unit)) :
    (T.addTap a z).score t d = T.score t (splitTap d).1 + (splitTap d).2 * a.b / t := by
  obtain ⟨⟨e, n⟩, rfl⟩ := splitTap.symm.surjective d
  rw [score_addTap, AddEquiv.apply_symm_apply]

lemma seat_addTap [Finite X] {s : Plane} {d e : Deg X (T.I ⊕ Unit)} :
    (T.addTap a z).seat.rel s d e ↔
      T.seat.rel s (splitTap d).1 (splitTap e).1 ∧
        (s = a.site → (splitTap d).2 = (splitTap e).2) := by
  rw [seat_rel, seat_rel]
  constructor
  · exact fun h => ⟨⟨h.1, fun i => h.2 (.inl i)⟩, h.2 (.inr ())⟩
  · intro h
    refine ⟨h.1.1, ?_⟩
    rintro (i | _)
    · exact h.1.2 i
    · exact h.2

end

variable [Finite L] [Finite X]

/-! ## Held values -/

/-! ## Row variables -/

omit [Finite L] [Finite X] in
lemma score_row_single (x : X) (n : ℕ) :
    T.score t (Finsupp.single x n, 0) = -(n * (T.row x).b / t) := by
  simp [score, neg_div]

/-! ## Products -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
