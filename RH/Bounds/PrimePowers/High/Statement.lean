-- Modified for the binary proof. See NOTICE.
module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Gain.Statement
public import Mathlib.Data.Nat.Log

public import RH.Tensor.Scalars.Defs
public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Prices.Rules.Defs
public import RH.Digits.Arithmetic.Defs
public import RH.Analysis.Windows.Dirichlet
public import RH.Tensor.Scalars.Value
public import RH.Primes.Bands.Band
public import RH.Primes.Bands.Scale

/-! All outputs have a common path on each family that retains the source rows. -/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real NumberField Primes OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith

/-- One common order-m certificate for each output, covering the whole core. -/
def CoreTags {L Y : Type} {n : ℕ} (m : ℕ) (core : Band) (v : FinPlace K)
    (z : Fin n → L → 𝓞 K) (ρ : ℝ) (U : Bose v.whole L Y) : Prop :=
  ∀ j, ∃ f, U.Tag v.resPrime.val m (Signal.C (v.toWhole ∘ z j)) f ∧
    ∀ x > (0 : ℝ), x * v.resPrime.val ∈ core.carrier →
      ∀ y : Plane, 0 < y 0 → |log (y 0) - log x| ≤ ρ → 3 / 4 * y 0 ≤ f y

/-- Use a receiving family W containing the required signal and tent
of each original sensor. The path can depend on W and on the place,
and is chosen once for all output lanes. -/
def JointWidth {L : Type} {n : ℕ} (m : ℕ) (core : Band)
    (V : View Plane L) (S : Sensors (𝓞 K) L) (z : Fin n → L → 𝓞 K) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ W : Sensors (𝓞 K) L, (∀ j, W.Has (S.z j) (S.tent j)) →
    ∀ v : FinPlace K, m < v.resPrime.val →
    ∀ {ε : ℝ}, 0 < ε → ∃ (Y : Type) (U : Bose v.whole L Y) (e : _ → Y),
      ((W.map v.toWhole).bose V).Path U e ε ∧ CoreTags m core v z ρ U

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
