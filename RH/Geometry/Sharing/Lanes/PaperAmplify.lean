module
public import RH.Geometry.Sharing.Lanes.PaperLaneJoint
public import RH.Bounds.Assembly.DemandAmplify
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open NumberField
open Thermal.Witness
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane
variable {K : Subfield ℂ} [NumberField K] {L : Type} [Fintype L]
  (r : Lane (𝓞 ℚ) L) (Z : Kit K) (j : 𝓞 ℚ →+* K) (t : ℝ) (V : View Plane L)

open Panel

theorem batch_no_charge (hi : Function.Injective j)
    (free : r.batch_full Z j t V ≤ r.batch_raw Z j t (r.batch_src V)) :
    amplified Z j r V t := by
  have decode : r.batch_final Z j t V ≤ r.batch_full Z j t V :=
    r.batch_interpolate Z j t V hi
  rw [batch_final_eq] at decode
  have h := Panel.nsmul_le r.b.pos (decode.trans (free.trans (r.batch_joint_src Z j t V)))
  exact Panel.toCosts.mp h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane
end
