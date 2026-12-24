-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.Station.Trial
public import RH.Prices.Compatibility.HPlus
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)

theorem requested : Tendsto Unified.Row.h (demand Z) (trial Z) := by
  rintro s ⟨r,hr⟩
  apply (above Z (P:=fun u => u.h ∈ s)).mpr
  let b : Unified.Form Z := (r,∅)
  filter_upwards [eventually_ge_atTop b] with q h u yes
  exact hr _ yes.1 (fun t ht => yes.2.1 t (h.1 ht))

theorem issued : Tendsto Unified.Row.h (plus Z) (trial Z) :=
  (requested Z).mono_left (plus_le Z)

end Certified.RationalRead.LocalBound.FiniteDemand
end
