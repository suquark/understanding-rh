module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Polynomial.Expr
public import RH.Digits.Corrections.Polynomial.Params
public import RH.Digits.Corrections.Window.API

/-!
# Clock correction formula interface

One formula for all the Correction terms together. Under matrix evaluation
it has an identity sufficient for the tag proof. It also satisfies extra
conditions on syntax needed in the width, peel and tag arguments.

The statement here makes no reference to the internal ordered factorization.
It will let the algebra and geometry proofs be developed independently.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- Specification of a correction formula.
* `d` counts the scaled letters along contributing paths, namely low
  letters (at most `d - m` occurrences) and pads.
* `leaves` and `mass` are different bounds: the first controls the
  number of actual split operations while the second controls widths.
* Every contributing path has a pad block with displacement at least `a`.
  Building this into the syntax simplifies the proof of Peel.
* For the tag test, apply `criterion` (with normalized letters, and
  `Expr.Homogeneous.eval_scale` to relate to integral computations). -/
structure IsCorrection (p : Params) {C : Type} [Fintype C] [DecidableEq C]
    (t : C → ℝ) (f : Expr C (Letter p.B)) : Prop where
  deg : f.deg (fun _ => 1) ≤ 2 * p.k
  cost : f.deg Letter.cost ≤ p.d - p.m
  homogeneous : f.Homogeneous Letter.scaled p.d
  leaves : (f.leaves : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 30)
  mass : (f.mass : ℝ) ≤ Real.exp (p.m * (p.B : ℝ) ^ 30)
  forces : f.Forces (fun i j l => l.isPad ∧ p.a ≤ t i - t j)
  criterion {R : Type} [Ring R] (T : Letter p.B → Matrix C C R) :
    Criterion t p.a p.b p.m p.k T (f.eval T)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
