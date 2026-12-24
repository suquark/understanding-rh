module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Width of one coefficient, measured at every complex embedding. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- For elements of rings of integers (or `ℤ`), a bound at every embedding.
The ring-generic form makes it easy to use, e.g., on `ℤ` and `𝓞 K` together;
of course for some rings (e.g., a finite field) it would hold vacuously. -/
def WidthLE {R : Type*} [Semiring R] (x : R) (h : ℝ) : Prop :=
  ∀ σ : R →+* ℂ, ‖σ x‖ ≤ Real.exp h

end OAI.NumberTheory.ExtendedRiemannHypothesis
