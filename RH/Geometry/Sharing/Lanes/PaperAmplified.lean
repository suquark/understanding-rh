module
public import RH.Geometry.Sharing.Models.PaperLaw
public import RH.Geometry.Sharing.Lanes.PaperAmplify
public import RH.Bounds.PrimePowers.Balance.SectorDominance
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
variable {K : Subfield ℂ} [NumberField K] {L α : Type} [Finite L] [Fintype α]
  (Z : Kit K) (j : 𝓞 ℚ →+* K) (t : ℝ) (V : View Plane L) (M : α → Mask) (x : α → L → 𝓞 ℚ)

open Panel
theorem measured_as_bill : measured Z j t V M x =
    Bose.Paper.measured (Bose.Paper.coldReadout Z j t)
      (Bose.empty (𝓞 ℚ) V) M (fun i => Signal.C (x i)) t := by
  rw [measured_eq,Bose.Paper.measured,Bose.Paper.bill,finsum_eq_sum_of_fintype]
  rfl

theorem measured_le_of_read {β : Type} [Fintype β]
    (N : β → Mask) (y : β → L → 𝓞 ℚ)
    (ht : 0 < t) (hm : ∀ i, (M i).profile 0 < 0)
    (hr : ∀ i, (V.maskBose N y).Read (Signal.C (x i)) (M i).profile) :
    measured Z j t V M x ≤ measured Z j t V N y := by
  rw [measured_as_bill,measured_as_bill]
  refine Bose.Paper.family_dom _ _ _ _ _ _ (fun T A z => Bose.Paper.lower Z j t ht T A z)
    (Bose.Paper.Upper.free Z j (Bose.Paper.upper Z j t ht L)) ?_
  intro i
  rw [Signal.rename_C]
  refine ⟨_,(hr i).sup (Bose.Read.tap (Bose.Taps.center _)),?_,le_sup_left⟩
  simpa using hm i

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
open Thermal.Witness
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane
variable {K : Subfield ℂ} [NumberField K] {L : Type} [Fintype L]
  (r : Lane (𝓞 ℚ) L) (Z : Kit K) (j : 𝓞 ℚ →+* K) (t : ℝ) (V : View Plane L)

theorem batch_free (ht : 0 < t) :
    r.batch_full Z j t V ≤ r.batch_raw Z j t (r.batch_src V) :=
  measured_le_of_read _ _ _ _ _ _ _ _ ht r.batch_combined_neg (r.batch_combined_read V)

theorem amplified_paper (hi : Function.Injective j) (ht : 0 < t) :
    amplified Z j r V t :=
  r.batch_no_charge Z j t V hi (r.batch_free Z j t V ht)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane
end
