-- Modified for the v2 source cleanup. See NOTICE.
import RH.Digits.Assembly.WholeAssembly
import RH.Primes.Tests.WholeEnd
import RH.Primes.Tests.BinaryEndInteger

/-! The arithmetic comparison uses the same length in every position
and two independent cuts of each terminal input in each lane. -/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Disk.Binary

namespace RampSingleBand
local instance nf : NumberField rationals := NumberField.of_ringEquiv ℚ rationals identify
theorem checked_at {J t : ℕ} (hJ : 100000 ≤ J) (ht : UniformDigits.OneParameters.threshold J ≤ t) :
    checkScale J t = true :=
  UniformDigits.Whole.checked_at hJ ht (UniformDigits.Whole.from_bits _ _)

theorem checked : IntegerCriterion := fun J hJ =>
  (eventually_ge_atTop (UniformDigits.OneParameters.threshold J)).mono fun _ ht => checked_at hJ ht

end RampSingleBand
