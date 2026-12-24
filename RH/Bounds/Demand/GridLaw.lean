module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.Reading.Extension

/-!
# Comparisons on the rational grid
Only strict rational comparisons occur in the edge guards. A bound
for every raw grid table is computed by summing 1+|a|² over its sites.
-/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology Set OneTarget
open scoped Classical
namespace Certified.Watch
open Kit
variable {K : Type} [Field K] {B : Kit K}

abbrev GridObj (K : Type) [Field K] := Obj K Grid

def place (x : GridObj K) : Entry K := Obj.map Survey.site x
end Certified.Watch
