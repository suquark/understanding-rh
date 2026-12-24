-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.Phase.Data
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R B : Type} [CommRing R] [Field B] {p : ℕ}

/-- Both readings use the same embedding. The second absolute value
is trivial, so every logarithm on that side is zero. -/
structure Scalar (D : LocalData R B p) (t : ℝ) (P H : AbsoluteValue B ℝ) : Prop where
  pos : 0 < t
  ultra : IsNonarchimedean P
  integral (r : R) : P (D.φ r) ≤ 1
  cold_log (x : B) : Real.log (H x) = 0
  hot : Real.log (P p) = -(D.c * Real.log p) / t

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
