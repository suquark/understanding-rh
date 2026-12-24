-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.Station.TrialMap
public import RH.Prices.Station.TrialBasic
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)

/-- An edge presents the same letter at two points. Its price is the distance times the
logarithm of the alphabet size, with no rationality assumption. -/
lemma requested_wire (a b : Plane) (U : Type) [Finite U] :
    Tendsto (fun u : Unified.Row K => u.H (Raw.edge K a b U).obj) (demand Z)
      (𝓝 (dist a b * log (Nat.card U))) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [(requested Z).eventually (trial_wire Z a b U (half_pos he))] with u e
  rw [Real.dist_eq]
  exact e.trans_lt (half_lt_self he)

end Certified.RationalRead.LocalBound.FiniteDemand
end
