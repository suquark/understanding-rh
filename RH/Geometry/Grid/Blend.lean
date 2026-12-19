module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Edges.Defs
public import RH.Tensor.Cost.Price

@[expose] public section
namespace GridApprox
open OAI.NumberTheory.Transcendence Tensor

noncomputable def position (u : Fin 2 → ℚ) : Plane :=
  WithLp.toLp 2 (fun i => (u i : ℝ))

end GridApprox
