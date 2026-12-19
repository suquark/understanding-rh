import RH.Digits.Arithmetic.Coord
import RH.Digits.Arithmetic.RatIntegerLine

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
noncomputable section

/-- A rational algebraic integer is read by its signed numerator. -/
@[instance_reducible] def rationalChart : IntegralChart ℚ :=
  ⟨Rat.integerIndex, algebraMap ℚ ℂ⟩

end
end OAI.NumberTheory.ExtendedRiemannHypothesis
