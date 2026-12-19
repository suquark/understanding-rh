module
public import RH.Geometry.Approximation.Pair

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

/-- The fee is evaluated before the input price. The two child tests
receive the same margin and the last summand pays for the extra pair. -/
noncomputable def pairFee (c : ℝ) (C : Pair) (F G : ℝ → ℝ) (δ : ℝ) : ℝ :=
  let m := min c δ
  F m + G m + (1 + ‖C.site‖ / (C.b - c + m))

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
