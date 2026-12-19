module
public import RH.Bounds.PrimePowers.Readout.LanePaths
public import RH.Digits.Arithmetic.Coord
public import RH.Bounds.PrimePowers.High.Statement
public import RH.Bounds.PrimePowers.Transfer.Local
public import RH.Bounds.PrimePowers.Low.Reach
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
public import RH.Bounds.PrimePowers.Low.Frob
import RH.Bounds.PrimePowers.Low.Expense
import RH.Bounds.PrimePowers.Readout.Read
import RH.Bounds.PrimePowers.Sensors.Holds
/-! Test integral signals directly, at every place and scale. No lifting of a general
residue-valued function is required. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
open Set
open Primes Real NumberField IsLocalRing
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
variable {E : Type} {S : Sensors (𝓞 K) E} {v : FinPlace K}
variable {μ ℓ ρ : ℝ}

def strip (s : Scale Q.q sa) (v : FinPlace K) (d : ℝ) : Set Plane :=
  { w | 0 < w 0 ∧ ∃ x > (0 : ℝ), x * v.resPrime.val ∈ s.core.carrier ∧
      |log (w 0) - log x| ≤ d }

/-- The same factor applies to every original reading, independently of the
residue characteristic and of any later extensions. -/
def Depth (S : Sensors (𝓞 K) E) (a : Low Q E) (ρ C : ℝ) : Prop :=
  ∀ x ∈ a.S.carrier, ∀ y : ℝ, 0 < y → |log y - log x| ≤ ρ →
    ∃ t, S.Has a.x t ∧ C * (a.v * y) ≤ t.W y

/-- One integer threshold suffices for the low sensors of this scale. -/
def lowCut (q J C : ℕ) : ℕ := max (max 32 (24*q)) ((8*(J*C)+4)^2)

private lemma reserve {n m b : ℝ} (hn : 0 ≤ n) (hm : 1 ≤ m) (hb : 2 ≤ b) :
    b ^ 2 / 2 * (n * (m ^ 2 * b ^ 50)) + n ≤ n * (m ^ 2 * b ^ 52) := by
  have hb' : 1 ≤ b := by linarith
  have h : 2 ≤ m ^ 2 * b ^ 52 :=
    (hb.trans (le_self_pow₀ hb' (show 52 ≠ 0 by decide))).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hm))
  calc
    _ = n * (m ^ 2 * b ^ 52 / 2 + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hn

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
