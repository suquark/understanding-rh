-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.PrimePowers.Balance.SectorAppend
public import RH.Bounds.Assembly.DemandPressure
public import RH.Bounds.PrimePowers.Readout.Change

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

open Activation Sensors Primes
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)
variable [Fintype L] (V : View Plane L) (S T : Sensors (𝓞 ℚ) L)
variable (v : FinPlace ℚ) (t : ℝ)

omit [NumberField K] [Fintype L] in
/-- Converting integral coefficients at the place and then at the
base field gives the original array. No scale changes here. -/
theorem whole_array :
    ((S.map v.toWhole).bose V).map (i.comp v.whole.subtype) =
      (S.bose V).map (Thermal.Witness.ints i) := by
  change (V.maskBose S.masks (fun a => v.toWhole ∘ S.z a)).map _ =
    (V.maskBose S.masks S.z).map (Thermal.Witness.ints i)
  rw [View.map_maskBose,View.map_maskBose]
  rfl

/-- Every cold reading is the corresponding sensor price with its
fixed dummy subtraction undone. -/
theorem whole_balance :
    showRows (plus Z) (point i V S t) + value (plus Z) (S.dummy t) =
      ((S.map v.toWhole).bose V).reader t Z (i.comp v.whole.subtype) := by
  have conv := congrArg (fun U => Graded.reader Z (Bose.graded U t))
    (whole_array i V S v)
  refine Eq.trans ?_ conv.symm
  rw [add_value]
  change _ = (Thermal.Witness.data (Thermal.Witness.ints i) V S.masks S.z t).reader Z
  simp only [point,sub_add_cancel]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
