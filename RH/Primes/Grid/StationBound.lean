import RH.Primes.Grid.ExactBands
import RH.Digits.Arithmetic.RatIntegerLine
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Floor.Div
import RH.Primes.Grid.ClassInputs
import RH.Digits.Recovery.Circuits.Foundation
import RH.Primes.Intervals.A40Price
import RH.Bounds.PrimePowers.High.Tents
import RH.Primes.Intervals.DilationHit
import RH.Primes.Rounding.Proof
import RH.Primes.Bands.FrobAPI
import RH.Digits.Comparison.ComparisonOn
import RH.Digits.Progress.UnboundedOn
import RH.Geometry.Reflection.Pages.Bound
import Mathlib.Analysis.Normed.Affine.AddTorsor
import RH.Geometry.Grid.Geodesic
import RH.Geometry.Reflection.Pages.Pages
import RH.Geometry.Integration.Width
import RH.Tensor.Wires.Basic
import RH.Tensor.Cost.Labels
import RH.Tensor.Wires.Triangle
import RH.Tensor.Wires.Restriction
import RH.Prices.Rules.Reveal
import RH.Tensor.Wires.Powers
import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import RH.Tensor.Wires.MeanWidth
import RH.Geometry.Grid.Plane
import RH.Digits.Recovery.Geometry.Mirror

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter NumberField Real Activation.High

open DigitSum TensorRate

/-- Each extra digit costs at most the number of bits of q. -/
def totalWidth (q a V : ℕ) := a * (Nat.log 2 q + 1) + V

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
