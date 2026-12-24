module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Requests.Reading
public import RH.Prices.Requests.Quotation

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open OneTarget FinitePrice
open Certified.Watch
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet
variable {K I : Type} [Field K] [Fintype I] {B : Kit K} {X : I → Plane}
  {T : Obj K I} {b : ℝ}

namespace Replies
variable (r : Replies B X)

lemma wire_close (i j : I) (U : Type) [Finite U] [Nonempty U] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w in atTop, |r.price w (Raw.edge K i j U).obj -
      dist (X i) (X j) * bits U| ≤ δ := by
  filter_upwards [Metric.tendsto_nhds.mp (r.wire i j U) δ hδ] with w h
  exact (show |_ - _| < _ from by simpa only [Real.dist_eq] using h).le

end Replies
end Certified.Kit.LocalSheet
end
