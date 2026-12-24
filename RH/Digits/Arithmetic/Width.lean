module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Arithmetic.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Width API

The second argument of `WidthLE` is the *log* width. As in the manuscript's
“Widths and representatives”, bounds concern all the embeddings. We allow
negative log width in this predicate alone; when using a nonnegative budget,
impose nonnegativity separately.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace WidthLE

section Semiring

variable {R : Type*} [Semiring R] {x y : R} {h k : ℝ}

lemma mono (hx : WidthLE x h) (h' : h ≤ k) : WidthLE x k :=
  fun σ => (hx σ).trans (Real.exp_le_exp.mpr h')

end Semiring

section Ring

variable {R : Type*} [Ring R] {x y : R} {h k : ℝ}

lemma intCast {n : ℤ} (hn : |(n : ℝ)| ≤ Real.exp h) : WidthLE (n : R) h := by
  intro σ
  rwa [map_intCast, Complex.norm_intCast]

end Ring

end WidthLE

open NumberField

variable {K : Type*} [Field K] [NumberField K] {x : 𝓞 K} {h : ℝ}

omit [NumberField K] in
lemma WidthLE.embedding (hx : WidthLE x h) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ Real.exp h :=
  hx (σ.comp (algebraMap _ _))

omit [NumberField K] in
lemma WidthLE.place (hx : WidthLE x h) (v : InfinitePlace K) :
    v x ≤ Real.exp h := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact hx.embedding _

end OAI.NumberTheory.ExtendedRiemannHypothesis
