import RH.Bounds.PrimePowers.High.Statement
import RH.Bounds.PrimePowers.Low.Frob
import RH.Bounds.PrimePowers.Gain.Statement
import RH.Coefficients.Phase.Basic
import RH.Geometry.Approximation.FinSup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The order-m path supplies all outputs on the fixed core.
Each old sensor is still available after a batch is appended. -/

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Primes
open NumberField Real
open scoped Classical

namespace BinaryExchange

variable {L : Type}

/-- One order-m profile on the full core for a specified output. -/
def Primary (m : ℕ) (core : Band) (z : L → 𝓞 ℚ) (ρ : ℝ) (v : FinPlace ℚ)
    {Y : Type} (U : Bose v.whole L Y) : Prop :=
  ∃ f, U.Tag v.resPrime.val m (Signal.C (v.toWhole ∘ z)) f ∧
    ∀ x > (0 : ℝ), x * v.resPrime.val ∈ core.carrier →
      ∀ w : Plane, 0 < w 0 → |log (w 0) - log x| ≤ ρ → 3 / 4 * w 0 ≤ f w

variable {m n : ℕ} {core : Band} {ρ : ℝ}
  {V : View Plane L} {S : Sensors (𝓞 ℚ) L} {y : Fin n → L → 𝓞 ℚ}

/-- At a fixed place and positive allowance, obtain all primary tags
on any W that still contains the required signals with their tents. -/
def Supply (m : ℕ) (core : Band) (V : View Plane L) (S : Sensors (𝓞 ℚ) L)
    (y : Fin n → L → 𝓞 ℚ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ W : Sensors (𝓞 ℚ) L, (∀ j, W.Has (S.z j) (S.tent j)) →
    ∀ v : FinPlace ℚ, m < v.resPrime.val →
    ∀ a : ℚ, 0 < a → ∃ (Y : Type) (U : Bose v.whole L Y) (e : _ → Y),
      ((W.map v.toWhole).bose V).Path U e a ∧ ∀ j, Primary m core (y j) ρ v U

theorem Supply.of_joint
    (joint : High.JointWidth m core V S y ρ) : Supply m core V S y ρ :=
  ⟨joint.1, fun W kept v hv a ha =>
    joint.2 W kept v hv (show 0 < (a:ℝ) by exact_mod_cast ha)⟩

theorem Supply.append (src : Supply m core V S y ρ) (T : Sensors (𝓞 ℚ) L) :
    Supply m core V (S ++ T) y ρ :=
  ⟨src.1, fun W kept => src.2 W (fun j => kept (Sum.inl j))⟩

end BinaryExchange
end
