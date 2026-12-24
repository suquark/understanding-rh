-- Modified for the binary construction. See NOTICE.
module
public import RH.Digits.Recovery.BinomialPrice

/-! The standalone comparison for a prescribed family of binomial reads. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Bose Bose.Paper Panel Activation Thermal.Witness
open scoped Classical

namespace UniformDigits.BinomialRead

variable {L X : Type} [Finite L] {U : Bose ℚ L X}
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)
    {t : ℝ} (ht : 0 < t)

variable {α β : Type} [Fintype α] [Fintype β] (V : View Plane L)
    (M : α → Mask) (x : α → L → 𝓞 ℚ) (N : β → Mask) (y : β → L → 𝓞 ℚ)

include ht in
theorem compare
    (read : ∀ j, ∃ g, (V.maskBose N (lift y)).Read (Signal.C (lift x j)) g ∧
        (M j).profile 0 < g 0 ∧ (M j).profile ≤ g) :
    Costs (plus Z) (rate (ints i) V M x t) (rate (ints i) V N y t) 0 := by
  rw [← le_rows,measured_eq,measured_eq]
  refine family_dom (coldReadout Z i t) (Bose.empty ℚ V) M (fun j => Signal.C (lift x j))
    N (fun j => Signal.C (lift y j)) (fun {_} _ T A z => lower Z i t ht T A z)
    (Upper.free Z i (upper Z i t ht L)) ?_
  intro j
  rw [Signal.rename_C]
  exact read j

end UniformDigits.BinomialRead
end
