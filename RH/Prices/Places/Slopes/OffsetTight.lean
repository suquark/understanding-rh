module
public import RH.Prices.Places.Slopes.OffsetBend
import Mathlib.Tactic.Positivity

/-! Keep the same cut, requested gain and price loss allowance.
Shrinking only the internal tolerance lets us prescribe a rational
addition per run. -/
@[expose] public noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain
namespace ExactPrice.Offset
namespace SlopeStep

def tail (t : Tent) :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Option t.J => -(t.branch j).a)

def limit (t : Tent) (d u peak ε : ℝ) :=
  min ε (min (-t.f d) (min (-t.g u) (peak/2)))

def height (t : Tent) (d u peak ε : ℝ) :=
  min (limit t d u peak ε/(u+1)) (tail t)

end SlopeStep
end ExactPrice.Offset
end
