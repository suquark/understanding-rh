module
public import RH.Bounds.PrimePowers.Low.GridSensor
public import RH.Digits.Comparison.Gain

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {E ι : Type} {n : ℕ}

/-- Admissibility for low signals indexed by `ι`, outputs in `n` lanes,
centered label view `V` on `E`. We always use finite nonempty `E`,
positive `n`, though not needed as parameters in the definition itself.
`C` is a size parameter, uniform across scales in final uses.

The integer a is fixed before choosing a scale. It counts the extra
digits in the output and is independent of the low-signal exponent C. -/
structure AdmissibleOn (Q : DigitPrime K) (s : Scale Q.q sa) (C a : ℕ)
    (V : View Plane E) [Fintype ι] (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 50) ((s.m : ℝ) ^ C)
  height (j : Fin n) (e : E) :
    WidthLE (y j e) (((s.m:ℝ) + a) * Q.c + Q.C)
  tag : ∀ [IntegralChart K] (b : Activation.LowSensors.Resolution),
    Activation.High.JointWidth s V (b.sensors lows) y (b.η^2/2)

end OAI.NumberTheory.ExtendedRiemannHypothesis
