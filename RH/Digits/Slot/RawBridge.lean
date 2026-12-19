import RH.Digits.Slot.RawDispatch
import RH.Digits.Rows.RawRotate
import RH.Digits.Residues.Propagation.UCover
import RH.Digits.Sharing.PairedNext

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation.LowSensors Observation DigitSum
open PriceDescent.Window Thermal.Witness Resonance
open ResidueGrowth

variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K]
  {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa}
  {J : Ice G (ZMod Q.q)} {plan : Plan} {r : ReadFrame} {D n : ℕ}

namespace ResidueGrowth.Ordinary
attribute [local instance] mainQ

def parameters {J A : ℕ} (hJ : 100000 ≤ J) (hA : 0 < A) : ScaleParams :=
  ⟨J,hJ,DilationGrid.small A,DilationGrid.small_pos hA⟩

variable {j A : ℕ}

theorem single_read (Q : DigitPrime ℚ) (J : Ice G (ZMod Q.q)) :
    ReadStep Q J := by
  intro pa t d n F _ _ W o z L hs hp E _ _ V w
  exact read_one_paired hs hp V w

end ResidueGrowth.Ordinary
end
