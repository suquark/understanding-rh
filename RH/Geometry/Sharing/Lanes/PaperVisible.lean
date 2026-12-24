module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Sharing.Lanes.PaperJoint
import RH.Prices.Views.Restrictions
import RH.Prices.Views.Pure
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K : Subfield ℂ} [NumberField K] {L X I : Type} [Finite L] [Finite X] [Finite I]
  (Z : Kit K)

abbrev reading (a : Graded K L X I) (r : a.LiveTest) (u : Unified.Row K) : ℝ :=
  a.evaluation r u.H

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
