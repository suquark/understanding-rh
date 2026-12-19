module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Grid.Plane
public import RH.Geometry.Grid.Schedule

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

/-- Grid maps can be evaluated on the translated boxes used in each averaging step. -/
abbrev Mesh (ι X : Type) := (ι → ℕ) → X

end OAI.NumberTheory.Transcendence.Schanuel.Cube
