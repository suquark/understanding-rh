-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Sampling.JLink
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)

open Window

def varying (w : ℚ ≃+* K) (v : Track K) {a : ℝ} (ha : 0 < a) (hv : v.At a) :
    Family (series Z) (Heat.av v.val.isNonarchimedean ha) (id : Plane → Plane) := by
  have h := given Z v ha hv
  exact ⟨reading v a,Flat.width,fun _ => dist,h.toLocal,h.toBounds,fun x y U _ _ δ hd =>
    near_link h.toProductKernel (X:=U) x y dist_nonneg (fun _ e => binary_channel Z v w ha hv x y e) δ hd,.inl rfl⟩

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
