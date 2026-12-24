import RH.Bounds.PrimePowers.Schedule.WholeEndUpper
import RH.Primes.Search.WindowJoin
import RH.Primes.Search.WideInitial
import RH.Primes.Search.WideStop
import RH.Certificates.Unified.BinaryListsKit
import RH.Primes.Tests.BinaryEndInteger

/-!
The fixed rational price comparison is the only remaining premise.
The length and the auxiliary prime table are fixed by J and t.
Each failed gap gives one sensor. At every scan point the prime table
applies to its retained middle interval and to each closed cell.
-/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Disk.Binary
open scoped Classical
namespace UniformDigits.Whole
open BinaryCompute (Params)

local instance nf : NumberField rationals := NumberField.of_ringEquiv ℚ rationals identify
local instance pb : PrimeBase rationals := PrimeBase.of_equiv identify

set_option maxHeartbeats 1300000 in
theorem checked_at {J t : ℕ} (hJ : 100000 ≤ J) (ht : OneParameters.threshold J ≤ t)
    (p : balance (input hJ ht) Lists.observations) :
    checkScale J t = true := by
  apply (checkScale_iff J t).mpr
  intro e he
  rcases le_or_gt t extra with small | big
  · exact short_window ((Nat.mul_le_mul_left 2 small).trans_lt (by decide : 2*extra < C₀)) e
  have ht₂ : 200 ≤ t := (le_max_left ..).trans ht
  have five : 5 ≤ t := (by decide : 5 ≤ 200).trans ht₂
  have enough : BinaryExchange.firstIndex J extra ≤ t :=
    max_le five (Nat.succ_le_of_lt ((Nat.div_le_self extra (8*J)).trans_lt big))
  let sz := Intervals.at_start hJ (max_le ht enough)
  let v := input hJ ht
  have hp : 2^128 ≤ v.P := le_rfl
  by_contra! fail
  obtain ⟨L,B,initial,hl,num,len,wide,_⟩ := RampWindow.Wide.gap_initial hJ sz he fail
  obtain ⟨start,pass,_⟩ := RampWindow.Wide.spacing_spec J t
  have ready : RampSingleBand.Ready J t L B (RampWindow.Wide.spacing J t) :=
    ⟨start,⟨RampSingleBand.stepOfGaps hJ sz initial hl num len wide start pass⟩⟩
  let _ := Lists.inhabited
  exact End.Single.no_initial Lists.observations v hp p initial ready
    enough (Intervals.count_le_cube hJ hl)

end UniformDigits.Whole
