module
public import RH.Prices.Rules.ProductFormula
public import RH.Coefficients.Sectors.Defs
public import RH.Coefficients.Bose.Face
public import RH.Bounds.PrimePowers.Readout.Defs
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
public import RH.Coefficients.Sectors.Basic
public import RH.Coefficients.Sectors.Product
public import RH.Prices.Views.Restrictions
public import RH.Prices.Rules.Defs
public import RH.Prices.Views.Expansion
public import RH.Prices.Rules.Basic
public import RH.Prices.Rules.Soft
public import RH.Coefficients.Sectors.Geometric
public import RH.Bounds.PrimePowers.Sensors.Bose
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Digits.Arithmetic.RatIntegerLine
public import RH.Digits.Arithmetic.Coord
public import RH.Bounds.PrimePowers.High.Tents
public import RH.Bounds.PrimePowers.High.Schedule
public import RH.Bounds.PrimePowers.Gain.Statement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Logic.Equiv.Prod
public import RH.Prices.Places.Sites.SitesCount
public import RH.Prices.Places.Projection.ReadGauge
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Algebra.Order.Floor.Ring
public import RH.Digits.Comparison.Gain
public import RH.Analysis.Windows.Dirichlet
public import RH.Tensor.Scalars.Value
public import RH.Primes.Bands.Band
public import RH.Primes.Bands.Scale
public import RH.Bounds.PrimePowers.High.Bridge
public import RH.Bounds.Reading.ExactFinal
public import RH.Digits.Progress.CarryOn
public import RH.Digits.Arithmetic.Basic


/-! The two conditions on the auxiliary modulus used in the paired comparison. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes
/-- One modulus must separate the input box and have bounded cost in the upper estimate. -/
structure AuxSupply (Q : DigitPrime ℚ) (m : ℕ) where
  prime : Nat.Primes
  lower : Q.q ^ (5*m) ≤ prime.val
  upper : Real.log prime.val ≤ 2*(m:ℝ)^2

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
