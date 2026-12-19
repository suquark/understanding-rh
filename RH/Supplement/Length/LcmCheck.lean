import RH.Prices.Places.Joint.PayerRows
import RH.Certificates.Detection.RationalDetector
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Payments.CommonGrid

def cap (g : GroundInput) := levelOf (sheet (requests (augment g)) (augment g).arithmetic)

theorem whole_sheet {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) (g : GroundInput)
    (l : List Amount) (ok : Certificate.check (augment g) l = true)
    (n : ℕ) (large : cap g ≤ n+1) :
    Meets g (ExactPrice.read (rounded n (Certificate.decodeAt w (augment g) l)) ∘ decode w) := by
  apply meet
  rw [← Test.rename_ok]
  exact unchanged w n _ _ large (Certificate.confirmed w ok)

end ExactPrice.Payments.CommonGrid
