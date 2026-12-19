module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.High.Install
public import RH.Bounds.PrimePowers.High.Tents
public import RH.Bounds.PrimePowers.Gain.Statement
public import RH.Bounds.PrimePowers.High.Schedule

public import RH.Bounds.PrimePowers.High.Eligible
public import RH.Bounds.PrimePowers.High.Parameters
public import RH.Bounds.PrimePowers.Readout.Cover
public import RH.Prices.Rules.ProductFormula
public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Prices.Rules.Defs
public import RH.Digits.Arithmetic.Defs
public import RH.Analysis.Windows.Dirichlet
public import RH.Tensor.Scalars.Value
public import RH.Primes.Bands.Band
public import RH.Primes.Bands.Scale

/-!
# High sensor theorem: statement
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real NumberField Primes OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

open OAI.NumberTheory.Transcendence.Arith

/-- One common order-m certificate for each output, covering the whole core. -/
def CoreTags {L Y : Type} {n : ℕ} (s : Scale q P) (v : FinPlace K)
    (z : Fin n → L → 𝓞 K) (ρ : ℝ) (U : Bose v.whole L Y) : Prop :=
  ∀ j, ∃ f, U.Tag v.resPrime.val s.m (Signal.C (v.toWhole ∘ z j)) f ∧
    ∀ x > (0 : ℝ), x * v.resPrime.val ∈ s.core.carrier →
      ∀ y : Plane, 0 < y 0 → |log (y 0) - log x| ≤ ρ → 3 / 4 * y 0 ≤ f y

/-- A single path works simultaneously for all outputs of the block.
The available rows are exactly the original ones followed by the installed batches. -/
def JointWidth {L : Type} {n : ℕ} (s : Scale q P)
    (V : View Plane L) (S : Sensors (𝓞 K) L) (z : Fin n → L → 𝓞 K) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ hist : Hist,
    let T := install (shape (radius P)) z S hist
    ∀ v : FinPlace K, s.m < v.resPrime.val →
    ∀ {ε : ℝ}, 0 < ε → ∃ (Y : Type) (U : Bose v.whole L Y) (e : _ → Y),
      ((T.map v.toWhole).bose V).Path U e ε ∧ CoreTags s v z ρ U

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
