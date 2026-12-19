module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Bounds.PrimePowers.Gain.Path
public import RH.Coefficients.Phase.Defs
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Analysis.Windows.Dirichlet
public import RH.Tensor.Scalars.Value
public import RH.Primes.Bands.Scale

/-!
# Tag eligibility from the low sensors
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real NumberField Primes OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith

variable {K L : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

/-- Radius of the low transfer in rational arithmetic. -/
def lowWidth (b m C : ℕ) : ℚ :=
  (1 / ((b : ℚ) * ((m:ℚ)^C)^3))^2 / 2

/-- Use the same mesh size in every batch. -/
def rowCount (low high : ℚ) : ℕ := ⌈6 / (min low high / 2)⌉₊

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
