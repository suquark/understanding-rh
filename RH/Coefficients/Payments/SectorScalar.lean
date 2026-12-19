module
public import RH.Coefficients.Phase.Charge
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R B : Type} [CommRing R] [Field B] {p : ℕ}

/-- Only the two scalar absolute values are needed before reading any
array. Both use the same embedding of the coefficient ring. -/
structure Scalar (D : LocalData R B p) (t : ℝ) (P H : AbsoluteValue B ℝ) : Prop where
  pos : 0 < t
  ultra : IsNonarchimedean P
  integral (r : R) : P (D.φ r) ≤ 1
  scaled (x : B) : Real.log (H x) = D.fraction t * Real.log (P x)
  hot : Real.log (P p) = -(D.c * Real.log p) / t

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
