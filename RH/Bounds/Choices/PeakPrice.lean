module
public import RH.Bounds.Choices.PeakJoint
public import RH.Bounds.Stage.StagePlan
public import RH.Bounds.Assembly.DemandAmplify
import all RH.Bounds.Reading.ExactFinal
import Mathlib.Tactic.Linarith

/-! The endpoint charges differ at every table. Thus a maximum can
miss the left target or exceed the right limit. Each price estimate
independently fixes which of these outcomes must occur eventually. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures
open RationalOnly Issue Residue

open Pullback SectorSchema ExactSites NumberField DigitLabels Real
open Activation Extraction Thermal.Witness
open Unified.Observation

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) (Z : Kit K)
    (j : 𝓞 ℚ →+* K) {L : Type} [Fintype L] [Nonempty L]
    {V : View Plane L} {T : Sensors (𝓞 ℚ) L}
    (table : Data L) (pr : Shows table.cols V.center) (a : Offset.Roster T)
    (moves : Intercepts (LinearRow.Rows T) (LinearRow.Taps T))
    {Q : DigitPrime ℚ} {ι : Type} [Fintype ι] {band : Primes.Band}
    {lows : ι → Low Q L} (points : LowPoints band lows) (n : ℕ)

namespace Peak
open CommonRow

include w pr in
omit [Nonempty L] in
theorem separated (hq : 8 ≤ log Q.q) (hn : 0 < n)
    (P : Plan) (same : P = concretePlan table a moves points n)
    : Separated P := by
  intro g l f
  by_contra! possible
  have fit : P.within (Residue.Claim.entry g l) f = true := by simpa using possible
  rw [Plan.within_iff,Residue.Claim.read_entry w] at fit
  let x := response (Certificate.decodeAt w g l)
  have lo := left_fee w table pr a moves points n x
  have hi := right_fee w table pr a moves points n x
  rw [← same] at lo hi
  rw [laneLoss] at lo
  have pos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [(abs_le.mp lo).1,(abs_le.mp hi).2,fit.1,fit.2,Temperatures.gap,
    pos,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n)]

end Peak
end ExactPrice.Temperatures
end
