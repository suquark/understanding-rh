module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Derivation.Projection

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open scoped Classical Pointwise
namespace Certified.Kit
variable {K I : Type} [Field K] [Fintype I] {D R : ℕ}


/-- The caller may ask for its own rational positions and any finite
numbered set of products and justified comparisons. No full price on
the requested sites is part of this interface. -/
def Seed (B : Kit K) := ∀ {I : Type} [Fintype I] [Nonempty I] (u : I → Site)
    (ε : ℚ), 0 < ε → Printable B u ε

end Certified.Kit

namespace Certified.Kit
variable {K I : Type} [Field K] [Fintype I] [Countable K]

open OneTarget.Survey

lemma shift_dist {X X' Y Y' : Plane} {e : ℝ} (a : dist X X' < e) (b : dist Y Y' < e) :
    |dist X Y - dist X' Y'| ≤ e+e := by
  have u := (abs_dist_sub_le _ _ Y).trans_lt a
  have v := (abs_dist_sub_le _ _ X').trans_lt b
  rw [dist_comm Y,dist_comm Y'] at v
  apply abs_le.mpr
  constructor <;> linarith only [abs_lt.mp u,abs_lt.mp v]

end Certified.Kit
