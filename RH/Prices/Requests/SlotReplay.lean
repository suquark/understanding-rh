module
public import RH.Prices.Requests.Reading

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open OneTarget FinitePrice
open Certified.Watch
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet
variable {K I : Type} [Field K] [Fintype I] {B : Kit K} {X : I → Plane}
  {T : Obj K I} {b : ℝ}

namespace Replies
variable (r : Replies B X)
theorem replay {J : Type} [Fintype J] (a : LowerTest K J) (Y : J → Plane)
    (ok : a.Allows (B.rules J).use) (size : Sized a Y)
    (f : J → I) {c : ℝ} (pos : 0 ≤ c)
    (metric : ∀ i j, c * dist (X (f i)) (X (f j)) = dist (Y i) (Y j)) :
    ∀ᶠ w in atTop, (a.value:ℝ) ≤ c*r.price w (Obj.map f a.T) := by
  filter_upwards [(r.law.pull f).lower a ok pos] with w bound
  apply bound
  intro i j
  simp only [← Raw.map_obj,Raw.map_edge]
  rw [r.two,metric,abs_sub_comm]
  exact (size.room.metric i j).trans (half_le_self (by exact_mod_cast a.pos.le))

end Replies
end Certified.Kit.LocalSheet
end
