module
public import RH.Prices.Places.Sampling.JLink
public import RH.Prices.Places.Family.JFamilyScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)

open Window

def varying (w : ℚ ≃+* K) (v : Track K) :
    Family (series Z) v.val.abv (id : Plane → Plane) := by
  have h := given Z v
  exact ⟨rate v,h.toLocal,h.toBounds,fun x y U _ _ δ hd =>
    near_link h.toProductKernel (X:=U) x y dist_nonneg (fun _ e => channel3 Z v w x y e) δ hd⟩

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
