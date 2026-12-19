module
public import RH.Digits.Residues.Survey.ResidueSweep
public import RH.Bounds.Pullback.PullTarget
public import RH.Bounds.Demand.FiniteCosts
import Mathlib.Tactic.Linarith

/-! Each candidate consists of a positive integer temperature, an integer
degree cutoff and a common ground prefix. Each inequality is certified
separately. Each uses the same list of physical coefficient tables. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures
open RationalOnly Issue Residue

abbrev Line := Lin Reading

def slack := PriceDescent.Grid.rounding 32

def up (f : Line) := f.plus (.const (slack.scale 4))

theorem up_ok (f : Line) (u : Reading → ℝ) :
    (up f).eval u = f.eval u + 4 * slack.val := by
  simp [up,Lin.eval,Amount.val_scale]

def leftFail (a : Line) (q : List Line) :=
  Test.all (fun f => Test.le (up f) a) q

theorem left_ok (a : Line) (q : List Line) (u : Reading → ℝ) :
    ¬ (leftFail a q).holds 0 u ↔
      ∃ f ∈ q, a.eval u < f.eval u + 4 * slack.val := by
  simp [leftFail,up_ok]

structure Plan where
  left : Line
  right : Line
  rows : ℕ → ℕ → List Line

end ExactPrice.Temperatures
end
