module
public import RH.Bounds.Stage.StageList
public import RH.Bounds.Stage.StageResult
public import RH.Bounds.Assembly.DemandAmplify
public import RH.Bounds.Reading.ExactFinal
import all RH.Bounds.Reading.ExactFinal
import Mathlib.Tactic.Ring

/-! The input lists include the integer tensor and the rational sites.
The remaining numbers are the per-letter shifts. Their required
precision is determined by the tested word, not by a global cutoff. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures
open RationalOnly Issue Residue

open Pullback SectorSchema ExactSites NumberField DigitLabels
open Activation Extraction Thermal.Witness
open Unified.Observation

abbrev Intercepts (X I : Type) := ℕ → ℕ → Shift.Source X I → Amount

def leftFee {m : ℕ} (q n : ℕ) (s : Fin m → Finset Coord) (v : Fin m → ℚ) :=
  (Copies.entry q s v n).sub
    ((Estimate.fixed ((Amount.ofNat q).scale ((n:ℚ)/12))).add (Estimate.rational 1))

def rightFee {m : ℕ} (q n : ℕ) (s : Fin m → Finset Coord) (v : Fin m → ℚ) :=
  (Estimate.rational (3*(n:ℚ)+1)).add
    ((⟨Copies.total q s v⟩ : Estimate).add (Estimate.rational n))

def program {L X I : Type} {m : ℕ} (q n : ℕ) (s : Fin m → Finset Coord) (v : Fin m → ℚ)
    (b : SectorSchema.Raw L X I) (moves : Intercepts X I) : Plan where
  left := line b.data (leftFee q n s v) 32
  right := line b.data (rightFee q n s v) 32
  rows k := concrete b (Shift.compute b (moves k) 32)

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) (Z : Kit K)
    (j : 𝓞 ℚ →+* K) {L : Type} [Fintype L] [Nonempty L]
    {V : View Plane L} {T : Sensors (𝓞 ℚ) L}
    (table : Data L) (pr : Shows table.cols V.center) (a : Offset.Roster T)
    (moves : Intercepts (LinearRow.Rows T) (LinearRow.Taps T))

variable {Q : DigitPrime ℚ} {ι : Type} [Fintype ι] {band : Primes.Band}
  {lows : ι → Low Q L} (points : LowPoints band lows) (n : ℕ)

def concretePlan := program Q.q n (points.points ∘ points.order.enum)
  (points.speed ∘ points.order.enum) (a.raw table) moves

omit [Nonempty L] in
include pr in
theorem left_fee (x : Unified.Row K) :
    |(concretePlan table a moves points n).left.eval (Claim.old w x) -
      (x.H (centerRaw K V).obj + (charge lows + n * Real.log Q.q - n/128) -
        (n * laneLoss Q.q + 1))| ≤ slack.val := by
  have e := (Copies.entry_ok points n).sub
    ((Estimate.gets_fixed ((Amount.ofNat Q.q).scale ((n:ℚ)/12))).add
      (Estimate.gets_rational 1))
  have cost : ((Amount.ofNat Q.q).scale ((n:ℚ)/12)).val = n * laneLoss Q.q := by
    rw [Amount.val_scale,Amount.val_nat,laneLoss]
    push_cast
    ring
  rw [cost,Rat.cast_one] at e
  rw [add_sub_assoc]
  exact line_ok w table pr e 32 x

omit [Nonempty L] in
include pr in
theorem right_fee (x : Unified.Row K) :
    |(concretePlan table a moves points n).right.eval (Claim.old w x) -
      (x.H (centerRaw K V).obj + ((3*n+1) + (charge lows + n)))| ≤ slack.val := by
  have tot : (⟨Copies.total Q.q (points.points ∘ points.order.enum)
      (points.speed ∘ points.order.enum)⟩ : Estimate).Gets (charge lows) :=
    Copies.total_gap points
  have e := (Estimate.gets_rational (3*(n:ℚ)+1)).add (tot.add (Estimate.gets_rational n))
  push_cast at e
  exact line_ok w table pr e 32 x

def prices (T : Sensors (𝓞 ℚ) L) (V : View Plane L)
    (m : Intercepts (LinearRow.Rows T) (LinearRow.Taps T)) :=
  ∀ k : ℕ, 0 < k → ∀ d i, |(m k d i).val -
    Shift.values (T.bose V) k (T.dummy k) i| ≤ (PriceDescent.Grid.rounding d).val

omit [Fintype ι] in
include pr in
theorem listing (h : prices T V moves) (k : ℕ) (hk : 0 < k) :
    Listing w Z (chargeRows j V T k) ((concretePlan table a moves points n).rows k) :=
  box_ok w Z j (a.fits table V k pr) (T.dummy k)
    (Shift.compute (a.raw table) (moves k) 32)
    (Shift.correct (T.bose V) k (T.dummy k) (a.raw table) (moves k) (h k hk) 32)

end ExactPrice.Temperatures
end
